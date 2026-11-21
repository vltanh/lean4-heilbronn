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

/-! The scalar contradiction of the CR/SH route BoundsRpmmpmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpmmppm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht10 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (414102259041/500000000000)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (469189/1000000)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨289, false, (109503/125000)⟩, ⟨129, false, (550922770763/1000000000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨247, false, (29365130857/40000000000)⟩, ⟨124, false, (108697167977/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (309211013699/500000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨18, false, (75011/100000)⟩, ⟨59, false, (162823354647/250000000000)⟩, ⟨58, false, (437527407567/500000000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨49, false, (104737752609/125000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨34, false, (195673899699/250000000000)⟩, ⟨29, false, (275966894947/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (530811/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨345, true, (65869/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (63896844153/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (54326100301/250000000000)⟩, ⟨37, true, (117741242667/1000000000000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨34, true, (284027649133/1000000000000)⟩, ⟨29, true, (6345541093/62500000000)⟩, ⟨28, true, (24772623717/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17480677857/100000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,4,5) true (469189/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((469189/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (109503/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((109503/125000))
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
    cap_seed hs (2,5,1) true (207195451399/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((207195451399/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (109503/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((109503/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (29365130857/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((29365130857/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108697167977/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108697167977/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (309211013699/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((309211013699/500000000000))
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
    cap_seed hs (0,5,1) true (32564600441/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((32564600441/50000000000))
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
    cap_seed hs (0,4,1) true (75011/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((75011/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (270265624581/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((270265624581/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (195673899699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((195673899699/250000000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (530811/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-530811/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (63896844153/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-63896844153/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (224839156427/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-224839156427/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,4) true (284027649133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-284027649133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (6345541093/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-6345541093/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (24772623717/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-24772623717/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (17480677857/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-17480677857/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 1 0 4 8 9
def clause : Clause := [[(-1,[48, 159]), (-1,[489, 15]), (-1,[89, 145]), (1,[49, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 74, 51], ⟨39, true, (303741/1000000)⟩⟩, ⟨.polynomial 1, [20, 77, 32], ⟨69, false, (344529/500000)⟩⟩, ⟨.polynomial 2, [97, 84, 94, 89, 32], ⟨13, true, (27287/250000)⟩⟩, ⟨.polynomial 3, [64, 50, 61, 53, 12], ⟨148, true, (35233/250000)⟩⟩, ⟨.polynomial 4, [91, 45, 85, 61, 27], ⟨357, true, (18949/125000)⟩⟩, ⟨.polynomial 5, [72, 46, 70, 50, 8], ⟨127, true, (125939/1000000)⟩⟩, ⟨.polynomial 6, [67, 47, 63, 51, 9], ⟨137, true, (9853/62500)⟩⟩, ⟨.polynomial 7, [90, 45, 80, 54, 29], ⟨489, true, (103409/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (103409/1000000)⟩, ⟨137, true, (9853/62500)⟩, ⟨127, true, (125939/1000000)⟩, ⟨357, true, (18949/125000)⟩, ⟨148, true, (35233/250000)⟩, ⟨13, true, (27287/250000)⟩, ⟨69, false, (344529/500000)⟩, ⟨39, true, (303741/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 42, 81, 45, 28], ⟨689, true, (60317/500000)⟩⟩, ⟨.polynomial 9, [89, 1, 82, 55, 33], ⟨589, true, (5573/50000)⟩⟩, ⟨.polynomial 10, [84, 1, 83, 42, 8], ⟨789, true, (27487/250000)⟩⟩, ⟨.polynomial 11, [47, 83, 64, 78, 67, 77, 25], ⟨136, true, (3343/31250)⟩⟩, ⟨.polynomial 12, [102, 65, 85, 82, 101, 66, 22], ⟨36, true, (47487/500000)⟩⟩, ⟨.polynomial 13, [50, 12, 89, 69, 91, 66, 17], ⟨16, true, (116147/1000000)⟩⟩, ⟨.polynomial 14, [4, 98, 87, 63, 94, 57, 36], ⟨469, true, (23051/200000)⟩⟩, ⟨.polynomial 15, [102, 60, 97, 74, 12, 63, 23], ⟨47, true, (158197/1000000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (158197/1000000)⟩, ⟨469, true, (23051/200000)⟩, ⟨16, true, (116147/1000000)⟩, ⟨36, true, (47487/500000)⟩, ⟨136, true, (3343/31250)⟩, ⟨789, true, (27487/250000)⟩, ⟨589, true, (5573/50000)⟩, ⟨689, true, (60317/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [99, 56, 8, 98, 89, 66, 17], ⟨49, true, (59991/200000)⟩⟩, ⟨.polynomial 17, [111, 58, 84, 98, 109, 65, 42], ⟨257, true, (101873/1000000)⟩⟩, ⟨.polynomial 18, [101, 54, 10, 4, 1, 55, 37], ⟨146, true, (134559/1000000)⟩⟩, ⟨.polynomial 19, [102, 54, 11, 98, 92, 64, 43], ⟨178, true, (7467/62500)⟩⟩, ⟨.polynomial 20, [52, 98, 94, 57, 95, 0, 20], ⟨67, true, (98447/1000000)⟩⟩, ⟨.polynomial 21, [5, 95, 63], ⟨49, true, (344197/1000000)⟩⟩, ⟨.polynomial 22, [8, 98, 59], ⟨18, true, (302147/1000000)⟩⟩, ⟨.polynomial 23, [2, 97, 55], ⟨69, true, (284447/1000000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (284447/1000000)⟩, ⟨18, true, (302147/1000000)⟩, ⟨49, true, (344197/1000000)⟩, ⟨67, true, (98447/1000000)⟩, ⟨178, true, (7467/62500)⟩, ⟨146, true, (134559/1000000)⟩, ⟨257, true, (101873/1000000)⟩, ⟨49, true, (59991/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 18, 65], ⟨125, true, (80203/250000)⟩⟩, ⟨.polynomial 25, [85, 78, 10], ⟨349, true, (60251/200000)⟩⟩, ⟨.polynomial 26, [19, 77, 61], ⟨139, true, (10739/31250)⟩⟩, ⟨.polynomial 27, [7, 62, 16], ⟨189, true, (16121/50000)⟩⟩, ⟨.polynomial 28, [4, 57], ⟨269, true, (6549/50000)⟩⟩, ⟨.polynomial 29, [111], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 30, [80], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [59, 91, 115, 18, 110, 24, 76], ⟨167, true, (100681/1000000)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (100681/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨269, true, (6549/50000)⟩, ⟨189, true, (16121/50000)⟩, ⟨139, true, (10739/31250)⟩, ⟨349, true, (60251/200000)⟩, ⟨125, true, (80203/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 73, 111, 113, 126, 100, 99], ⟨247, true, (303371/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 74, 112, 114, 116, 80, 29], ⟨478, true, (126403/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [55, 73, 108, 115, 125, 98, 5], ⟨267, true, (98423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 72, 111, 21, 120, 85, 82], ⟨456, true, (8217/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [56, 73, 112, 22, 20, 81, 2], ⟨467, true, (21251/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [57, 74, 113, 23, 110, 9], ⟨689, true, (126017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [55, 2, 102, 104, 105, 13], ⟨126, true, (12981/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [55, 20, 0, 105, 50, 41], ⟨169, false, (61489/125000)⟩⟩]
def state4 : List Endpoint := [⟨169, false, (61489/125000)⟩, ⟨126, true, (12981/125000)⟩, ⟨689, true, (126017/1000000)⟩, ⟨467, true, (21251/200000)⟩, ⟨456, true, (8217/62500)⟩, ⟨267, true, (98423/1000000)⟩, ⟨478, true, (126403/1000000)⟩, ⟨247, true, (303371/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, false, (61489/125000)⟩, ⟨126, true, (12981/125000)⟩, ⟨689, true, (126017/1000000)⟩, ⟨467, true, (21251/200000)⟩, ⟨267, true, (98423/1000000)⟩, ⟨478, true, (126403/1000000)⟩, ⟨247, true, (303371/1000000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨349, true, (60251/200000)⟩, ⟨125, true, (80203/250000)⟩, ⟨69, true, (284447/1000000)⟩, ⟨18, true, (302147/1000000)⟩, ⟨49, true, (344197/1000000)⟩, ⟨146, true, (134559/1000000)⟩, ⟨257, true, (101873/1000000)⟩, ⟨136, true, (3343/31250)⟩, ⟨589, true, (5573/50000)⟩, ⟨489, true, (103409/1000000)⟩, ⟨137, true, (9853/62500)⟩, ⟨127, true, (125939/1000000)⟩, ⟨357, true, (18949/125000)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (469189/1000000)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨129, false, (550922770763/1000000000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨247, false, (29365130857/40000000000)⟩, ⟨124, false, (108697167977/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (309211013699/500000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨18, false, (75011/100000)⟩, ⟨59, false, (162823354647/250000000000)⟩, ⟨58, false, (437527407567/500000000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨49, false, (104737752609/125000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨29, false, (275966894947/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530811/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨345, true, (65869/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨34, true, (284027649133/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17480677857/100000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 21, 22, 28, 30, 32, 33, 34, 35, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 72, 73, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 119, 120, 121, 122, 123, 124, 127, 128, 132, 133, 134, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [36, 3, 4, 76, 79, 69, 65], ⟨368, true, (58281/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [35, 57, 23, 18, 40, 32, 9], ⟨347, false, (335613/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [35, 55, 76, 3, 80, 65, 64], ⟨456, true, (4201/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [36, 56, 77, 4, 9, 63, 8], ⟨467, true, (15073/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 20, 22, 75, 101, 100, 98], ⟨26, true, (120597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [3, 1, 72, 76, 85, 82, 27], ⟨126, true, (73491/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [36, 62, 27, 29, 35, 34], ⟨378, false, (288001/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [35, 60, 6, 25, 77, 67, 12], ⟨467, true, (7703/62500)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (7703/62500)⟩, ⟨378, false, (288001/500000)⟩, ⟨126, true, (73491/500000)⟩, ⟨26, true, (120597/1000000)⟩, ⟨467, true, (15073/125000)⟩, ⟨456, true, (4201/31250)⟩, ⟨347, false, (335613/500000)⟩, ⟨368, true, (58281/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [36, 61, 7, 26, 19, 67, 28], ⟨469, true, (159737/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [36, 61, 73, 30, 82, 72, 70], ⟨457, true, (12329/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [3, 61, 9, 77, 19, 96, 24], ⟨16, true, (156799/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [36, 67, 71, 1, 107, 106, 105], ⟨27, true, (136849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 68, 72, 2, 105, 104, 21], ⟨37, true, (321053/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [38, 69, 73, 3, 51, 50], ⟨247, false, (348897/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [39, 70, 74, 4, 91, 26], ⟨127, true, (31539/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [40, 71, 75, 5, 46, 23], ⟨347, false, (561717/1000000)⟩⟩]
def state6 : List Endpoint := [⟨347, false, (561717/1000000)⟩, ⟨127, true, (31539/250000)⟩, ⟨247, false, (348897/500000)⟩, ⟨37, true, (321053/1000000)⟩, ⟨27, true, (136849/1000000)⟩, ⟨16, true, (156799/1000000)⟩, ⟨457, true, (12329/100000)⟩, ⟨469, true, (159737/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [40, 68, 73, 76, 107, 5, 29], ⟨67, true, (136147/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [41, 69, 74, 77, 75, 70, 19], ⟨678, true, (98581/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [18, 68, 70, 25, 81, 15, 79], ⟨457, true, (135997/1000000)⟩⟩, ⟨.polynomial 31, [115, 57], ⟨25, true, (87459/500000)⟩⟩, ⟨.polynomial 32, [110, 61], ⟨148, true, (3317/20000)⟩⟩, ⟨.polynomial 33, [16, 112, 97], ⟨24, true, (306597/1000000)⟩⟩, ⟨.polynomial 0, [9, 105, 86], ⟨39, true, (507053/1000000)⟩⟩, ⟨.polynomial 34, [12, 107, 76], ⟨18, true, (342799/1000000)⟩⟩]
def state7 : List Endpoint := [⟨18, true, (342799/1000000)⟩, ⟨39, true, (507053/1000000)⟩, ⟨24, true, (306597/1000000)⟩, ⟨148, true, (3317/20000)⟩, ⟨25, true, (87459/500000)⟩, ⟨457, true, (135997/1000000)⟩, ⟨678, true, (98581/1000000)⟩, ⟨67, true, (136147/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨18, true, (342799/1000000)⟩, ⟨39, true, (507053/1000000)⟩, ⟨24, true, (306597/1000000)⟩, ⟨148, true, (3317/20000)⟩, ⟨25, true, (87459/500000)⟩, ⟨457, true, (135997/1000000)⟩, ⟨678, true, (98581/1000000)⟩, ⟨67, true, (136147/1000000)⟩, ⟨347, false, (561717/1000000)⟩, ⟨127, true, (31539/250000)⟩, ⟨247, false, (348897/500000)⟩, ⟨37, true, (321053/1000000)⟩, ⟨27, true, (136849/1000000)⟩, ⟨469, true, (159737/1000000)⟩, ⟨467, true, (7703/62500)⟩, ⟨378, false, (288001/500000)⟩, ⟨126, true, (73491/500000)⟩, ⟨456, true, (4201/31250)⟩, ⟨368, true, (58281/500000)⟩, ⟨689, true, (126017/1000000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨49, true, (344197/1000000)⟩, ⟨257, true, (101873/1000000)⟩, ⟨136, true, (3343/31250)⟩, ⟨589, true, (5573/50000)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨129, false, (550922770763/1000000000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨124, false, (108697167977/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨59, false, (162823354647/250000000000)⟩, ⟨58, false, (437527407567/500000000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨49, false, (104737752609/125000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨29, false, (275966894947/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530811/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨345, true, (65869/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 21, 23, 26, 31, 32, 33, 34, 39, 41, 42, 43, 48, 49, 50, 52, 54, 55, 56, 57, 59, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 121] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [7, 74, 48], ⟨69, true, (322147/1000000)⟩⟩, ⟨.polynomial 36, [70, 69, 18], ⟨245, true, (20027/62500)⟩⟩, ⟨.polynomial 37, [27, 11, 55], ⟨125, true, (321029/1000000)⟩⟩, ⟨.polynomial 38, [67, 64, 17], ⟨347, true, (4832/15625)⟩⟩, ⟨.polynomial 39, [68, 64, 17], ⟨349, true, (345737/1000000)⟩⟩, ⟨.polynomial 40, [31, 23, 55], ⟨138, true, (158269/500000)⟩⟩, ⟨.polynomial 41, [67, 24, 12], ⟨378, true, (308143/1000000)⟩⟩, ⟨.polynomial 42, [25, 67, 26], ⟨389, true, (335579/1000000)⟩⟩]
def state8 : List Endpoint := [⟨389, true, (335579/1000000)⟩, ⟨378, true, (308143/1000000)⟩, ⟨138, true, (158269/500000)⟩, ⟨349, true, (345737/1000000)⟩, ⟨347, true, (4832/15625)⟩, ⟨125, true, (321029/1000000)⟩, ⟨245, true, (20027/62500)⟩, ⟨69, true, (322147/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [13, 64, 61], ⟨145, true, (321997/1000000)⟩⟩, ⟨.polynomial 44, [29, 58, 57], ⟨169, true, (286681/1000000)⟩⟩, ⟨.polynomial 45, [95, 4, 32, 81, 56], ⟨123, true, (1601/15625)⟩⟩, ⟨.polynomial 46, [96, 4, 22, 82, 57], ⟨237, true, (21651/200000)⟩⟩, ⟨.polynomial 47, [97, 4, 13, 83, 58], ⟨239, true, (144977/1000000)⟩⟩, ⟨.polynomial 48, [35, 4, 93, 78, 45], ⟨14, true, (121143/500000)⟩⟩, ⟨.polynomial 5, [84, 67, 11, 70, 43], ⟨127, true, (7887/62500)⟩⟩, ⟨.polynomial 7, [96, 42, 88, 73, 56], ⟨489, true, (21859/200000)⟩⟩]
def state9 : List Endpoint := [⟨489, true, (21859/200000)⟩, ⟨127, true, (7887/62500)⟩, ⟨14, true, (121143/500000)⟩, ⟨239, true, (144977/1000000)⟩, ⟨237, true, (21651/200000)⟩, ⟨123, true, (1601/15625)⟩, ⟨169, true, (286681/1000000)⟩, ⟨145, true, (321997/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [94, 0, 89, 73, 59], ⟨589, true, (5671/50000)⟩⟩, ⟨.polynomial 49, [77, 19, 16, 89, 18, 86, 53], ⟨36, true, (120577/1000000)⟩⟩, ⟨.polynomial 11, [8, 90, 78, 88, 41, 87, 54], ⟨136, true, (22931/200000)⟩⟩, ⟨.polynomial 50, [21, 80, 88, 30, 101, 7, 27], ⟨26, true, (121839/1000000)⟩⟩, ⟨.polynomial 13, [70, 21, 95, 43, 20, 80, 50], ⟨16, true, (160863/1000000)⟩⟩, ⟨.polynomial 15, [104, 77, 101, 17, 43, 26, 53], ⟨47, true, (99963/500000)⟩⟩, ⟨.polynomial 51, [18, 74, 81, 13, 17, 75, 54], ⟨479, true, (20929/200000)⟩⟩, ⟨.polynomial 17, [25, 76, 93, 102, 107, 28, 67], ⟨257, true, (177/1600)⟩⟩]
def state10 : List Endpoint := [⟨257, true, (177/1600)⟩, ⟨479, true, (20929/200000)⟩, ⟨47, true, (99963/500000)⟩, ⟨16, true, (160863/1000000)⟩, ⟨26, true, (121839/1000000)⟩, ⟨136, true, (22931/200000)⟩, ⟨36, true, (120577/1000000)⟩, ⟨589, true, (5671/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [105, 14, 8, 3, 48, 74, 63], ⟨146, true, (37019/250000)⟩⟩, ⟨.polynomial 52, [91, 75, 16, 43, 87, 79, 46], ⟨568, true, (34379/250000)⟩⟩, ⟨.polynomial 53, [81, 44, 49, 80, 21, 76, 47], ⟨689, true, (134027/1000000)⟩⟩, ⟨.polynomial 54, [7, 109, 96], ⟨24, true, (307839/1000000)⟩⟩, ⟨.polynomial 55, [10, 110, 92], ⟨34, true, (306577/1000000)⟩⟩, ⟨.polynomial 21, [7, 103, 6], ⟨49, true, (397571/1000000)⟩⟩, ⟨.polynomial 22, [9, 105, 80], ⟨18, true, (346863/1000000)⟩⟩, ⟨.polynomial 24, [7, 16, 84], ⟨125, true, (329817/1000000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (329817/1000000)⟩, ⟨18, true, (346863/1000000)⟩, ⟨49, true, (397571/1000000)⟩, ⟨34, true, (306577/1000000)⟩, ⟨24, true, (307839/1000000)⟩, ⟨689, true, (134027/1000000)⟩, ⟨568, true, (34379/250000)⟩, ⟨146, true, (37019/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [88, 9, 81], ⟨149, true, (58129/200000)⟩⟩, ⟨.polynomial 28, [32, 80], ⟨269, true, (7417/50000)⟩⟩, ⟨.polynomial 30, [25], ⟨134, false, (678003/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [77, 88, 112, 114, 7, 33, 105], ⟨247, true, (32989/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [78, 89, 113, 115, 117, 94, 39], ⟨478, true, (129961/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [77, 88, 111, 116, 17, 105, 3], ⟨267, true, (5251/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [77, 11, 37, 113, 123, 109, 25], ⟨236, true, (24631/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [76, 14, 55, 108, 73, 67], ⟨169, false, (245937/500000)⟩⟩]
def state12 : List Endpoint := [⟨169, false, (245937/500000)⟩, ⟨236, true, (24631/250000)⟩, ⟨267, true, (5251/50000)⟩, ⟨478, true, (129961/1000000)⟩, ⟨247, true, (32989/100000)⟩, ⟨134, false, (678003/1000000)⟩, ⟨269, true, (7417/50000)⟩, ⟨149, true, (58129/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [50, 54, 2, 109, 111, 103, 33], ⟨368, true, (121673/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [76, 91, 108, 57, 39, 32, 99], ⟨456, true, (28767/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [77, 92, 109, 58, 6, 98, 5], ⟨467, true, (12589/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [51, 0, 104, 107, 128, 15, 55], ⟨26, true, (135829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [52, 1, 105, 108, 33, 114, 29], ⟨126, true, (81939/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [76, 95, 4, 26, 41, 101, 8], ⟨467, true, (4009/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [77, 96, 5, 27, 41, 13, 30], ⟨469, true, (86571/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [62, 53, 6, 108, 69, 124, 16], ⟨16, true, (165821/1000000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (165821/1000000)⟩, ⟨469, true, (86571/500000)⟩, ⟨467, true, (4009/31250)⟩, ⟨126, true, (81939/500000)⟩, ⟨26, true, (135829/1000000)⟩, ⟨467, true, (12589/100000)⟩, ⟨456, true, (28767/200000)⟩, ⟨368, true, (121673/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨16, true, (165821/1000000)⟩, ⟨469, true, (86571/500000)⟩, ⟨467, true, (4009/31250)⟩, ⟨126, true, (81939/500000)⟩, ⟨26, true, (135829/1000000)⟩, ⟨456, true, (28767/200000)⟩, ⟨368, true, (121673/1000000)⟩, ⟨169, false, (245937/500000)⟩, ⟨236, true, (24631/250000)⟩, ⟨267, true, (5251/50000)⟩, ⟨478, true, (129961/1000000)⟩, ⟨134, false, (678003/1000000)⟩, ⟨149, true, (58129/200000)⟩, ⟨125, true, (329817/1000000)⟩, ⟨49, true, (397571/1000000)⟩, ⟨34, true, (306577/1000000)⟩, ⟨24, true, (307839/1000000)⟩, ⟨689, true, (134027/1000000)⟩, ⟨568, true, (34379/250000)⟩, ⟨257, true, (177/1600)⟩, ⟨479, true, (20929/200000)⟩, ⟨136, true, (22931/200000)⟩, ⟨589, true, (5671/50000)⟩, ⟨14, true, (121143/500000)⟩, ⟨169, true, (286681/1000000)⟩, ⟨145, true, (321997/1000000)⟩, ⟨69, true, (322147/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨457, true, (135997/1000000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨129, false, (550922770763/1000000000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨124, false, (108697167977/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨58, false, (437527407567/500000000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨49, false, (104737752609/125000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530811/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨345, true, (65869/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 29, 31, 34, 38, 39, 47, 52, 53, 58, 68, 70, 71, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [34, 55, 57, 28, 16, 27, 84], ⟨27, true, (141589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 56, 58, 29, 16, 84, 32], ⟨37, true, (64949/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [36, 57, 59, 30, 72, 15], ⟨127, true, (127631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [37, 58, 60, 31, 41, 14], ⟨347, false, (333/625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [38, 59, 61, 32, 60, 22, 57], ⟨678, true, (1567/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [38, 57, 25, 62, 87, 5, 31], ⟨67, true, (72793/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 57, 58, 36, 31, 11, 64], ⟨457, true, (36477/250000)⟩⟩, ⟨.polynomial 31, [23, 50], ⟨25, true, (96499/500000)⟩⟩]
def state14 : List Endpoint := [⟨25, true, (96499/500000)⟩, ⟨457, true, (36477/250000)⟩, ⟨67, true, (72793/500000)⟩, ⟨678, true, (1567/15625)⟩, ⟨347, false, (333/625)⟩, ⟨127, true, (127631/1000000)⟩, ⟨37, true, (64949/200000)⟩, ⟨27, true, (141589/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [12, 90, 77], ⟨24, true, (321829/1000000)⟩⟩, ⟨.polynomial 0, [7, 83, 69], ⟨39, true, (102149/200000)⟩⟩, ⟨.polynomial 34, [10, 85, 63], ⟨18, true, (351821/1000000)⟩⟩, ⟨.polynomial 35, [5, 85, 62], ⟨69, true, (165793/500000)⟩⟩, ⟨.polynomial 36, [81, 80, 17], ⟨245, true, (65967/200000)⟩⟩, ⟨.polynomial 37, [32, 10, 68], ⟨125, true, (41407/125000)⟩⟩, ⟨.polynomial 38, [79, 76, 16], ⟨347, true, (19643/62500)⟩⟩, ⟨.polynomial 39, [80, 76, 16], ⟨349, true, (179571/500000)⟩⟩]
def state15 : List Endpoint := [⟨349, true, (179571/500000)⟩, ⟨347, true, (19643/62500)⟩, ⟨125, true, (41407/125000)⟩, ⟨245, true, (65967/200000)⟩, ⟨69, true, (165793/500000)⟩, ⟨18, true, (351821/1000000)⟩, ⟨39, true, (102149/200000)⟩, ⟨24, true, (321829/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [37, 22, 69], ⟨138, true, (20583/62500)⟩⟩, ⟨.polynomial 41, [79, 23, 12], ⟨378, true, (314961/1000000)⟩⟩, ⟨.polynomial 42, [24, 79, 35], ⟨389, true, (3487/10000)⟩⟩, ⟨.polynomial 43, [12, 76, 74], ⟨145, true, (82977/250000)⟩⟩, ⟨.polynomial 45, [105, 3, 51, 91, 70], ⟨123, true, (13083/125000)⟩⟩, ⟨.polynomial 47, [106, 2, 11, 92, 71], ⟨239, true, (14787/100000)⟩⟩, ⟨.polynomial 57, [45, 81, 103, 2, 71], ⟨148, true, (83431/500000)⟩⟩, ⟨.polynomial 48, [54, 3, 103, 89, 60], ⟨14, true, (245471/1000000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (245471/1000000)⟩, ⟨148, true, (83431/500000)⟩, ⟨239, true, (14787/100000)⟩, ⟨123, true, (13083/125000)⟩, ⟨145, true, (82977/250000)⟩, ⟨389, true, (3487/10000)⟩, ⟨378, true, (314961/1000000)⟩, ⟨138, true, (20583/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 5, [94, 79, 10, 81, 58], ⟨127, true, (63933/500000)⟩⟩, ⟨.polynomial 7, [106, 47, 98, 84, 70], ⟨489, true, (687/6250)⟩⟩, ⟨.polynomial 9, [104, 0, 99, 84, 73], ⟨589, true, (28407/250000)⟩⟩, ⟨.polynomial 49, [88, 18, 15, 99, 17, 96, 68], ⟨36, true, (30897/250000)⟩⟩, ⟨.polynomial 58, [38, 36, 10, 97, 92, 37, 24], ⟨268, true, (97339/1000000)⟩⟩, ⟨.polynomial 15, [112, 86, 109, 14, 60, 22, 66], ⟨47, true, (20473/100000)⟩⟩, ⟨.polynomial 51, [15, 84, 90, 10, 14, 85, 67], ⟨479, true, (53841/500000)⟩⟩, ⟨.polynomial 17, [22, 86, 101, 110, 115, 24, 79], ⟨257, true, (56871/500000)⟩⟩]
def state17 : List Endpoint := [⟨257, true, (56871/500000)⟩, ⟨479, true, (53841/500000)⟩, ⟨47, true, (20473/100000)⟩, ⟨268, true, (97339/1000000)⟩, ⟨36, true, (30897/250000)⟩, ⟨589, true, (28407/250000)⟩, ⟨489, true, (687/6250)⟩, ⟨127, true, (63933/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [113, 56, 6, 32, 46, 85, 76], ⟨146, true, (154487/1000000)⟩⟩, ⟨.polynomial 52, [100, 86, 13, 39, 96, 89, 44], ⟨568, true, (150443/1000000)⟩⟩, ⟨.polynomial 53, [46, 40, 66, 90, 18, 87, 45], ⟨689, true, (74279/500000)⟩⟩, ⟨.polynomial 55, [7, 117, 100], ⟨34, true, (77397/250000)⟩⟩, ⟨.polynomial 21, [6, 110, 5], ⟨49, true, (101353/250000)⟩⟩, ⟨.polynomial 24, [5, 12, 92], ⟨125, true, (20913/62500)⟩⟩, ⟨.polynomial 56, [95, 7, 90], ⟨149, true, (146841/500000)⟩⟩, ⟨.polynomial 30, [19], ⟨134, false, (167023/250000)⟩⟩]
def state18 : List Endpoint := [⟨134, false, (167023/250000)⟩, ⟨149, true, (146841/500000)⟩, ⟨125, true, (20913/62500)⟩, ⟨49, true, (101353/250000)⟩, ⟨34, true, (77397/250000)⟩, ⟨689, true, (74279/500000)⟩, ⟨568, true, (150443/1000000)⟩, ⟨146, true, (154487/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨134, false, (167023/250000)⟩, ⟨149, true, (146841/500000)⟩, ⟨125, true, (20913/62500)⟩, ⟨49, true, (101353/250000)⟩, ⟨34, true, (77397/250000)⟩, ⟨689, true, (74279/500000)⟩, ⟨568, true, (150443/1000000)⟩, ⟨146, true, (154487/1000000)⟩, ⟨257, true, (56871/500000)⟩, ⟨479, true, (53841/500000)⟩, ⟨268, true, (97339/1000000)⟩, ⟨589, true, (28407/250000)⟩, ⟨489, true, (687/6250)⟩, ⟨127, true, (63933/500000)⟩, ⟨14, true, (245471/1000000)⟩, ⟨148, true, (83431/500000)⟩, ⟨239, true, (14787/100000)⟩, ⟨123, true, (13083/125000)⟩, ⟨145, true, (82977/250000)⟩, ⟨378, true, (314961/1000000)⟩, ⟨349, true, (179571/500000)⟩, ⟨347, true, (19643/62500)⟩, ⟨245, true, (65967/200000)⟩, ⟨69, true, (165793/500000)⟩, ⟨18, true, (351821/1000000)⟩, ⟨24, true, (321829/1000000)⟩, ⟨25, true, (96499/500000)⟩, ⟨457, true, (36477/250000)⟩, ⟨347, false, (333/625)⟩, ⟨27, true, (141589/1000000)⟩, ⟨467, true, (4009/31250)⟩, ⟨126, true, (81939/500000)⟩, ⟨26, true, (135829/1000000)⟩, ⟨136, true, (22931/200000)⟩, ⟨169, true, (286681/1000000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨129, false, (550922770763/1000000000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨124, false, (108697167977/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨58, false, (437527407567/500000000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨49, false, (104737752609/125000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 29, 31, 32, 33, 36, 39, 42, 43, 44, 61, 64, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 61, 81, 83, 32, 72, 31], ⟨267, true, (27309/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 62, 82, 84, 86, 66, 16], ⟨478, true, (65053/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 7, 25, 81, 91, 77, 18], ⟨236, true, (98831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [51, 10, 34, 76, 48, 42], ⟨169, false, (24593/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [39, 34, 3, 77, 79, 73, 23], ⟨368, true, (61291/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [51, 64, 15, 36, 27, 23, 70], ⟨456, true, (36807/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [34, 36, 74, 76, 95, 31, 35], ⟨26, true, (141423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [35, 37, 75, 77, 24, 81, 20], ⟨126, true, (33787/200000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (33787/200000)⟩, ⟨26, true, (141423/1000000)⟩, ⟨456, true, (36807/250000)⟩, ⟨368, true, (61291/500000)⟩, ⟨169, false, (24593/50000)⟩, ⟨236, true, (98831/1000000)⟩, ⟨478, true, (65053/500000)⟩, ⟨267, true, (27309/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [50, 67, 3, 41, 29, 71, 6], ⟨467, true, (128991/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [51, 68, 4, 42, 29, 10, 21], ⟨469, true, (176157/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [51, 15, 77, 5, 47, 34, 90], ⟨16, true, (16793/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [51, 72, 74, 38, 36, 37, 99], ⟨27, true, (3671/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 73, 75, 39, 16, 99, 49], ⟨37, true, (162619/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [53, 74, 76, 40, 87, 15], ⟨127, true, (25683/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [54, 75, 77, 41, 58, 14], ⟨347, false, (105227/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [55, 76, 78, 42, 77, 21, 74], ⟨678, true, (20481/200000)⟩⟩]
def state20 : List Endpoint := [⟨678, true, (20481/200000)⟩, ⟨347, false, (105227/200000)⟩, ⟨127, true, (25683/200000)⟩, ⟨37, true, (162619/500000)⟩, ⟨27, true, (3671/25000)⟩, ⟨16, true, (16793/100000)⟩, ⟨469, true, (176157/1000000)⟩, ⟨467, true, (128991/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [55, 74, 25, 79, 102, 5, 39], ⟨67, true, (36999/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 74, 75, 53, 35, 11, 81], ⟨457, true, (5937/40000)⟩⟩, ⟨.polynomial 31, [43, 67], ⟨25, true, (201769/1000000)⟩⟩, ⟨.polynomial 33, [12, 105, 92], ⟨24, true, (327423/1000000)⟩⟩, ⟨.polynomial 0, [7, 98, 86], ⟨39, true, (255619/500000)⟩⟩, ⟨.polynomial 34, [10, 100, 80], ⟨18, true, (35393/100000)⟩⟩, ⟨.polynomial 35, [5, 100, 79], ⟨69, true, (83499/250000)⟩⟩, ⟨.polynomial 36, [96, 95, 17], ⟨245, true, (83307/250000)⟩⟩]
def state21 : List Endpoint := [⟨245, true, (83307/250000)⟩, ⟨69, true, (83499/250000)⟩, ⟨18, true, (35393/100000)⟩, ⟨39, true, (255619/500000)⟩, ⟨24, true, (327423/1000000)⟩, ⟨25, true, (201769/1000000)⟩, ⟨457, true, (5937/40000)⟩, ⟨67, true, (36999/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [32, 10, 85], ⟨125, true, (335157/1000000)⟩⟩, ⟨.polynomial 38, [95, 93, 16], ⟨347, true, (314991/1000000)⟩⟩, ⟨.polynomial 39, [96, 93, 16], ⟨349, true, (362157/1000000)⟩⟩, ⟨.polynomial 40, [60, 22, 86], ⟨138, true, (330237/1000000)⟩⟩, ⟨.polynomial 41, [96, 23, 12], ⟨378, true, (317987/1000000)⟩⟩, ⟨.polynomial 42, [24, 96, 34], ⟨389, true, (18207/50000)⟩⟩, ⟨.polynomial 43, [12, 93, 91], ⟨145, true, (13377/40000)⟩⟩, ⟨.polynomial 45, [120, 3, 68, 106, 87], ⟨123, true, (104821/1000000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (104821/1000000)⟩, ⟨145, true, (13377/40000)⟩, ⟨389, true, (18207/50000)⟩, ⟨378, true, (317987/1000000)⟩, ⟨138, true, (330237/1000000)⟩, ⟨349, true, (362157/1000000)⟩, ⟨347, true, (314991/1000000)⟩, ⟨125, true, (335157/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨123, true, (104821/1000000)⟩, ⟨145, true, (13377/40000)⟩, ⟨389, true, (18207/50000)⟩, ⟨378, true, (317987/1000000)⟩, ⟨349, true, (362157/1000000)⟩, ⟨347, true, (314991/1000000)⟩, ⟨125, true, (335157/1000000)⟩, ⟨245, true, (83307/250000)⟩, ⟨69, true, (83499/250000)⟩, ⟨18, true, (35393/100000)⟩, ⟨39, true, (255619/500000)⟩, ⟨24, true, (327423/1000000)⟩, ⟨25, true, (201769/1000000)⟩, ⟨457, true, (5937/40000)⟩, ⟨347, false, (105227/200000)⟩, ⟨27, true, (3671/25000)⟩, ⟨16, true, (16793/100000)⟩, ⟨467, true, (128991/1000000)⟩, ⟨126, true, (33787/200000)⟩, ⟨26, true, (141423/1000000)⟩, ⟨368, true, (61291/500000)⟩, ⟨236, true, (98831/1000000)⟩, ⟨478, true, (65053/500000)⟩, ⟨267, true, (27309/250000)⟩, ⟨134, false, (167023/250000)⟩, ⟨149, true, (146841/500000)⟩, ⟨49, true, (101353/250000)⟩, ⟨589, true, (28407/250000)⟩, ⟨14, true, (245471/1000000)⟩, ⟨136, true, (22931/200000)⟩, ⟨169, true, (286681/1000000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨129, false, (550922770763/1000000000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨124, false, (108697167977/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨58, false, (437527407567/500000000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨49, false, (104737752609/125000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 23, 24, 25, 27, 29, 30, 31, 32, 33, 35, 43, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 47, [85, 2, 10, 71, 52], ⟨239, true, (150611/1000000)⟩⟩, ⟨.polynomial 57, [29, 62, 82, 2, 52], ⟨148, true, (168309/1000000)⟩⟩, ⟨.polynomial 48, [35, 3, 82, 69, 41], ⟨14, true, (6157/25000)⟩⟩, ⟨.polynomial 5, [73, 60, 9, 62, 39], ⟨127, true, (25701/200000)⟩⟩, ⟨.polynomial 7, [85, 31, 77, 65, 51], ⟨489, true, (54993/500000)⟩⟩, ⟨.polynomial 9, [83, 0, 78, 65, 54], ⟨589, true, (2273/20000)⟩⟩, ⟨.polynomial 49, [69, 17, 14, 78, 16, 75, 49], ⟨36, true, (12449/100000)⟩⟩, ⟨.polynomial 58, [29, 28, 10, 76, 72, 30, 21], ⟨268, true, (19991/200000)⟩⟩]
def state23 : List Endpoint := [⟨268, true, (19991/200000)⟩, ⟨36, true, (12449/100000)⟩, ⟨589, true, (2273/20000)⟩, ⟨489, true, (54993/500000)⟩, ⟨127, true, (25701/200000)⟩, ⟨14, true, (6157/25000)⟩, ⟨148, true, (168309/1000000)⟩, ⟨239, true, (150611/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [91, 67, 88, 13, 41, 21, 47], ⟨47, true, (41153/200000)⟩⟩, ⟨.polynomial 51, [14, 65, 71, 10, 13, 66, 48], ⟨479, true, (2167/20000)⟩⟩, ⟨.polynomial 17, [21, 67, 80, 89, 94, 23, 60], ⟨257, true, (28687/250000)⟩⟩, ⟨.polynomial 18, [92, 41, 6, 27, 37, 66, 57], ⟨146, true, (77799/500000)⟩⟩, ⟨.polynomial 53, [37, 32, 46, 70, 16, 67, 36], ⟨689, true, (76067/500000)⟩⟩, ⟨.polynomial 55, [6, 95, 79], ⟨34, true, (31049/100000)⟩⟩, ⟨.polynomial 21, [5, 88, 4], ⟨49, true, (81423/200000)⟩⟩, ⟨.polynomial 24, [4, 11, 72], ⟨125, true, (336253/1000000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (336253/1000000)⟩, ⟨49, true, (81423/200000)⟩, ⟨34, true, (31049/100000)⟩, ⟨689, true, (76067/500000)⟩, ⟨146, true, (77799/500000)⟩, ⟨257, true, (28687/250000)⟩, ⟨479, true, (2167/20000)⟩, ⟨47, true, (41153/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 56, [75, 6, 70], ⟨149, true, (5887/20000)⟩⟩, ⟨.polynomial 30, [18], ⟨134, false, (26623/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 75, 95, 97, 37, 86, 36], ⟨267, true, (110757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 76, 96, 98, 100, 80, 17], ⟨478, true, (130313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 7, 28, 95, 105, 91, 19], ⟨236, true, (49561/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 9, 39, 90, 62, 56], ⟨169, false, (98371/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [53, 39, 3, 91, 93, 87, 25], ⟨368, true, (24597/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [65, 78, 15, 41, 30, 24, 84], ⟨456, true, (9291/62500)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (9291/62500)⟩, ⟨368, true, (24597/200000)⟩, ⟨169, false, (98371/200000)⟩, ⟨236, true, (49561/500000)⟩, ⟨478, true, (130313/1000000)⟩, ⟨267, true, (110757/1000000)⟩, ⟨134, false, (26623/40000)⟩, ⟨149, true, (5887/20000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [38, 41, 88, 90, 109, 35, 39], ⟨26, true, (143953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [39, 42, 89, 91, 25, 95, 21], ⟨126, true, (42491/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [64, 81, 3, 55, 31, 85, 6], ⟨467, true, (807/6250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [65, 82, 4, 56, 31, 10, 22], ⟨469, true, (35367/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [65, 15, 91, 5, 61, 37, 104], ⟨16, true, (84589/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [65, 86, 88, 42, 40, 41, 113], ⟨27, true, (18649/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [66, 87, 89, 43, 16, 113, 63], ⟨37, true, (162693/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [67, 88, 90, 44, 101, 15], ⟨127, true, (32171/250000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (32171/250000)⟩, ⟨37, true, (162693/500000)⟩, ⟨27, true, (18649/125000)⟩, ⟨16, true, (84589/500000)⟩, ⟨469, true, (35367/200000)⟩, ⟨467, true, (807/6250)⟩, ⟨126, true, (42491/250000)⟩, ⟨26, true, (143953/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨127, true, (32171/250000)⟩, ⟨37, true, (162693/500000)⟩, ⟨27, true, (18649/125000)⟩, ⟨16, true, (84589/500000)⟩, ⟨469, true, (35367/200000)⟩, ⟨467, true, (807/6250)⟩, ⟨126, true, (42491/250000)⟩, ⟨26, true, (143953/1000000)⟩, ⟨456, true, (9291/62500)⟩, ⟨368, true, (24597/200000)⟩, ⟨169, false, (98371/200000)⟩, ⟨236, true, (49561/500000)⟩, ⟨478, true, (130313/1000000)⟩, ⟨267, true, (110757/1000000)⟩, ⟨134, false, (26623/40000)⟩, ⟨149, true, (5887/20000)⟩, ⟨49, true, (81423/200000)⟩, ⟨689, true, (76067/500000)⟩, ⟨257, true, (28687/250000)⟩, ⟨479, true, (2167/20000)⟩, ⟨589, true, (2273/20000)⟩, ⟨14, true, (6157/25000)⟩, ⟨145, true, (13377/40000)⟩, ⟨69, true, (83499/250000)⟩, ⟨24, true, (327423/1000000)⟩, ⟨457, true, (5937/40000)⟩, ⟨136, true, (22931/200000)⟩, ⟨169, true, (286681/1000000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨129, false, (550922770763/1000000000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨124, false, (108697167977/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨58, false, (437527407567/500000000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨49, false, (104737752609/125000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 26, 29, 33, 40, 43, 45, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [33, 54, 56, 25, 37, 14], ⟨347, false, (262221/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [33, 52, 20, 57, 80, 4, 24], ⟨67, true, (7437/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [34, 53, 21, 58, 57, 54, 19], ⟨678, true, (25749/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 53, 54, 32, 25, 11, 60], ⟨457, true, (37293/250000)⟩⟩, ⟨.polynomial 31, [28, 46], ⟨25, true, (51319/250000)⟩⟩, ⟨.polynomial 33, [12, 84, 71], ⟨24, true, (329953/1000000)⟩⟩, ⟨.polynomial 0, [7, 77, 65], ⟨39, true, (255693/500000)⟩⟩, ⟨.polynomial 34, [10, 79, 59], ⟨18, true, (177589/500000)⟩⟩]
def state27 : List Endpoint := [⟨18, true, (177589/500000)⟩, ⟨39, true, (255693/500000)⟩, ⟨24, true, (329953/1000000)⟩, ⟨25, true, (51319/250000)⟩, ⟨457, true, (37293/250000)⟩, ⟨678, true, (25749/250000)⟩, ⟨67, true, (7437/50000)⟩, ⟨347, false, (262221/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [6, 79, 58], ⟨69, true, (16737/50000)⟩⟩, ⟨.polynomial 36, [75, 74, 17], ⟨245, true, (5229/15625)⟩⟩, ⟨.polynomial 37, [28, 10, 64], ⟨125, true, (21027/62500)⟩⟩, ⟨.polynomial 38, [74, 72, 16], ⟨347, true, (3939/12500)⟩⟩, ⟨.polynomial 39, [75, 72, 16], ⟨349, true, (72567/200000)⟩⟩, ⟨.polynomial 40, [39, 22, 65], ⟨138, true, (4133/12500)⟩⟩, ⟨.polynomial 41, [75, 23, 11], ⟨378, true, (318981/1000000)⟩⟩, ⟨.polynomial 42, [24, 75, 32], ⟨389, true, (368119/1000000)⟩⟩]
def state28 : List Endpoint := [⟨389, true, (368119/1000000)⟩, ⟨378, true, (318981/1000000)⟩, ⟨138, true, (4133/12500)⟩, ⟨349, true, (72567/200000)⟩, ⟨347, true, (3939/12500)⟩, ⟨125, true, (21027/62500)⟩, ⟨245, true, (5229/15625)⟩, ⟨69, true, (16737/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [12, 72, 70], ⟨145, true, (83793/250000)⟩⟩, ⟨.polynomial 45, [99, 3, 47, 85, 66], ⟨123, true, (10489/100000)⟩⟩, ⟨.polynomial 47, [100, 2, 11, 86, 67], ⟨239, true, (151321/1000000)⟩⟩, ⟨.polynomial 57, [40, 77, 97, 2, 67], ⟨148, true, (2109/12500)⟩⟩, ⟨.polynomial 48, [50, 3, 97, 84, 56], ⟨14, true, (6163/25000)⟩⟩, ⟨.polynomial 5, [88, 75, 10, 77, 54], ⟨127, true, (64357/500000)⟩⟩, ⟨.polynomial 7, [100, 42, 92, 80, 66], ⟨489, true, (109993/1000000)⟩⟩, ⟨.polynomial 9, [98, 0, 93, 80, 69], ⟨589, true, (28413/250000)⟩⟩]
def state29 : List Endpoint := [⟨589, true, (28413/250000)⟩, ⟨489, true, (109993/1000000)⟩, ⟨127, true, (64357/500000)⟩, ⟨14, true, (6163/25000)⟩, ⟨148, true, (2109/12500)⟩, ⟨239, true, (151321/1000000)⟩, ⟨123, true, (10489/100000)⟩, ⟨145, true, (83793/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 49, [84, 18, 15, 93, 17, 90, 64], ⟨36, true, (62427/500000)⟩⟩, ⟨.polynomial 58, [37, 36, 10, 91, 87, 38, 24], ⟨268, true, (20167/200000)⟩⟩, ⟨.polynomial 51, [14, 79, 85, 9, 13, 80, 62], ⟨479, true, (27129/250000)⟩⟩, ⟨.polynomial 17, [21, 81, 94, 103, 108, 23, 74], ⟨257, true, (57577/500000)⟩⟩, ⟨.polynomial 18, [106, 55, 5, 31, 44, 80, 71], ⟨146, true, (155937/1000000)⟩⟩, ⟨.polynomial 53, [44, 38, 60, 84, 16, 81, 43], ⟨689, true, (76553/500000)⟩⟩, ⟨.polynomial 55, [5, 109, 93], ⟨34, true, (155427/500000)⟩⟩, ⟨.polynomial 24, [3, 9, 85], ⟨125, true, (84217/250000)⟩⟩]
def state30 : List Endpoint := [⟨125, true, (84217/250000)⟩, ⟨34, true, (155427/500000)⟩, ⟨689, true, (76553/500000)⟩, ⟨146, true, (155937/1000000)⟩, ⟨257, true, (57577/500000)⟩, ⟨479, true, (27129/250000)⟩, ⟨268, true, (20167/200000)⟩, ⟨36, true, (62427/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 56, [88, 5, 83], ⟨149, true, (73629/250000)⟩⟩, ⟨.polynomial 30, [16], ⟨134, false, (166207/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [79, 88, 108, 110, 41, 99, 40], ⟨267, true, (22253/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [80, 89, 109, 111, 113, 93, 15], ⟨478, true, (130371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 6, 27, 108, 118, 104, 17], ⟨236, true, (49599/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [78, 8, 43, 103, 75, 69], ⟨169, false, (245927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [66, 43, 3, 104, 106, 100, 23], ⟨368, true, (61559/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [78, 91, 13, 45, 29, 22, 97], ⟨456, true, (149159/1000000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (149159/1000000)⟩, ⟨368, true, (61559/500000)⟩, ⟨169, false, (245927/500000)⟩, ⟨236, true, (49599/500000)⟩, ⟨478, true, (130371/1000000)⟩, ⟨267, true, (22253/200000)⟩, ⟨134, false, (166207/250000)⟩, ⟨149, true, (73629/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨456, true, (149159/1000000)⟩, ⟨368, true, (61559/500000)⟩, ⟨169, false, (245927/500000)⟩, ⟨236, true, (49599/500000)⟩, ⟨478, true, (130371/1000000)⟩, ⟨267, true, (22253/200000)⟩, ⟨134, false, (166207/250000)⟩, ⟨149, true, (73629/250000)⟩, ⟨125, true, (84217/250000)⟩, ⟨34, true, (155427/500000)⟩, ⟨689, true, (76553/500000)⟩, ⟨257, true, (57577/500000)⟩, ⟨479, true, (27129/250000)⟩, ⟨589, true, (28413/250000)⟩, ⟨489, true, (109993/1000000)⟩, ⟨127, true, (64357/500000)⟩, ⟨14, true, (6163/25000)⟩, ⟨123, true, (10489/100000)⟩, ⟨145, true, (83793/250000)⟩, ⟨349, true, (72567/200000)⟩, ⟨347, true, (3939/12500)⟩, ⟨69, true, (16737/50000)⟩, ⟨18, true, (177589/500000)⟩, ⟨24, true, (329953/1000000)⟩, ⟨25, true, (51319/250000)⟩, ⟨457, true, (37293/250000)⟩, ⟨347, false, (262221/500000)⟩, ⟨27, true, (18649/125000)⟩, ⟨467, true, (807/6250)⟩, ⟨136, true, (22931/200000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨58, false, (437527407567/500000000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 19, 22, 23, 27, 28, 31, 32, 34, 35, 36, 39, 42, 45, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [26, 28, 60, 62, 81, 23, 27], ⟨26, true, (144983/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [27, 29, 61, 63, 18, 67, 16], ⟨126, true, (10641/62500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [39, 53, 3, 31, 22, 57, 6], ⟨467, true, (129147/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [40, 54, 4, 32, 22, 10, 17], ⟨469, true, (44249/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [40, 14, 63, 5, 36, 26, 76], ⟨16, true, (169609/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [40, 58, 60, 30, 28, 29, 85], ⟨27, true, (150181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 59, 61, 31, 15, 85, 38], ⟨37, true, (162723/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [42, 60, 62, 32, 73, 15], ⟨127, true, (25757/200000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (25757/200000)⟩, ⟨37, true, (162723/500000)⟩, ⟨27, true, (150181/1000000)⟩, ⟨16, true, (169609/1000000)⟩, ⟨469, true, (44249/250000)⟩, ⟨467, true, (129147/1000000)⟩, ⟨126, true, (10641/62500)⟩, ⟨26, true, (144983/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 61, 63, 33, 47, 14], ⟨347, false, (523939/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 59, 21, 64, 87, 4, 30], ⟨67, true, (74487/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 60, 22, 65, 64, 61, 20], ⟨678, true, (2579/25000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 60, 61, 42, 29, 11, 67], ⟨457, true, (4669/31250)⟩⟩, ⟨.polynomial 31, [35, 54], ⟨25, true, (103431/500000)⟩⟩, ⟨.polynomial 33, [12, 91, 78], ⟨24, true, (330983/1000000)⟩⟩, ⟨.polynomial 0, [7, 84, 72], ⟨39, true, (255723/500000)⟩⟩, ⟨.polynomial 34, [10, 86, 66], ⟨18, true, (355609/1000000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (355609/1000000)⟩, ⟨39, true, (255723/500000)⟩, ⟨24, true, (330983/1000000)⟩, ⟨25, true, (103431/500000)⟩, ⟨457, true, (4669/31250)⟩, ⟨678, true, (2579/25000)⟩, ⟨67, true, (74487/500000)⟩, ⟨347, false, (523939/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [6, 86, 65], ⟨69, true, (167487/500000)⟩⟩, ⟨.polynomial 36, [82, 81, 17], ⟨245, true, (335159/1000000)⟩⟩, ⟨.polynomial 37, [29, 10, 71], ⟨125, true, (336939/1000000)⟩⟩, ⟨.polynomial 38, [81, 79, 16], ⟨347, true, (315147/1000000)⟩⟩, ⟨.polynomial 39, [82, 79, 16], ⟨349, true, (90749/250000)⟩⟩, ⟨.polynomial 40, [50, 22, 72], ⟨138, true, (330773/1000000)⟩⟩, ⟨.polynomial 41, [82, 23, 11], ⟨378, true, (159639/500000)⟩⟩, ⟨.polynomial 42, [24, 82, 33], ⟨389, true, (46153/125000)⟩⟩]
def state34 : List Endpoint := [⟨389, true, (46153/125000)⟩, ⟨378, true, (159639/500000)⟩, ⟨138, true, (330773/1000000)⟩, ⟨349, true, (90749/250000)⟩, ⟨347, true, (315147/1000000)⟩, ⟨125, true, (336939/1000000)⟩, ⟨245, true, (335159/1000000)⟩, ⟨69, true, (167487/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 43, [12, 79, 77], ⟨145, true, (20963/62500)⟩⟩, ⟨.polynomial 45, [106, 3, 57, 92, 73], ⟨123, true, (104913/1000000)⟩⟩, ⟨.polynomial 47, [107, 2, 11, 93, 74], ⟨239, true, (151521/1000000)⟩⟩, ⟨.polynomial 57, [43, 84, 104, 2, 74], ⟨148, true, (10553/62500)⟩⟩, ⟨.polynomial 48, [60, 3, 104, 91, 66], ⟨14, true, (49319/200000)⟩⟩, ⟨.polynomial 5, [95, 82, 10, 84, 64], ⟨127, true, (128797/1000000)⟩⟩, ⟨.polynomial 7, [107, 43, 99, 87, 74], ⟨489, true, (54997/500000)⟩⟩, ⟨.polynomial 49, [90, 17, 14, 99, 16, 96, 72], ⟨36, true, (62497/500000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (62497/500000)⟩, ⟨489, true, (54997/500000)⟩, ⟨127, true, (128797/1000000)⟩, ⟨14, true, (49319/200000)⟩, ⟨148, true, (10553/62500)⟩, ⟨239, true, (151521/1000000)⟩, ⟨123, true, (104913/1000000)⟩, ⟨145, true, (20963/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨36, true, (62497/500000)⟩, ⟨489, true, (54997/500000)⟩, ⟨127, true, (128797/1000000)⟩, ⟨14, true, (49319/200000)⟩, ⟨148, true, (10553/62500)⟩, ⟨239, true, (151521/1000000)⟩, ⟨123, true, (104913/1000000)⟩, ⟨145, true, (20963/62500)⟩, ⟨378, true, (159639/500000)⟩, ⟨349, true, (90749/250000)⟩, ⟨347, true, (315147/1000000)⟩, ⟨245, true, (335159/1000000)⟩, ⟨69, true, (167487/500000)⟩, ⟨18, true, (355609/1000000)⟩, ⟨24, true, (330983/1000000)⟩, ⟨25, true, (103431/500000)⟩, ⟨457, true, (4669/31250)⟩, ⟨347, false, (523939/1000000)⟩, ⟨27, true, (150181/1000000)⟩, ⟨467, true, (129147/1000000)⟩, ⟨126, true, (10641/62500)⟩, ⟨26, true, (144983/1000000)⟩, ⟨368, true, (61559/500000)⟩, ⟨169, false, (245927/500000)⟩, ⟨236, true, (49599/500000)⟩, ⟨478, true, (130371/1000000)⟩, ⟨267, true, (22253/200000)⟩, ⟨134, false, (166207/250000)⟩, ⟨149, true, (73629/250000)⟩, ⟨136, true, (22931/200000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 16, 18, 19, 20, 23, 26, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 58, [25, 24, 8, 64, 60, 26, 17], ⟨268, true, (20221/200000)⟩⟩, ⟨.polynomial 51, [11, 52, 58, 8, 10, 53, 39], ⟨479, true, (108561/1000000)⟩⟩, ⟨.polynomial 17, [16, 54, 67, 76, 81, 18, 47], ⟨257, true, (115311/1000000)⟩⟩, ⟨.polynomial 53, [31, 25, 36, 56, 12, 53, 30], ⟨689, true, (15339/100000)⟩⟩, ⟨.polynomial 55, [4, 81, 65], ⟨34, true, (155497/500000)⟩⟩, ⟨.polynomial 24, [2, 7, 57], ⟨125, true, (84277/250000)⟩⟩, ⟨.polynomial 56, [60, 4, 55], ⟨149, true, (294561/1000000)⟩⟩, ⟨.polynomial 30, [14], ⟨134, false, (41537/62500)⟩⟩]
def state36 : List Endpoint := [⟨134, false, (41537/62500)⟩, ⟨149, true, (294561/1000000)⟩, ⟨125, true, (84277/250000)⟩, ⟨34, true, (155497/500000)⟩, ⟨689, true, (15339/100000)⟩, ⟨257, true, (115311/1000000)⟩, ⟨479, true, (108561/1000000)⟩, ⟨268, true, (20221/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 60, 80, 82, 29, 71, 28], ⟨267, true, (55727/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 61, 81, 83, 85, 65, 13], ⟨478, true, (13039/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 6, 22, 80, 90, 76, 15], ⟨236, true, (99219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [41, 30, 2, 75, 77, 71, 19], ⟨368, true, (123157/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [52, 62, 11, 32, 23, 19, 68], ⟨456, true, (74661/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [30, 32, 72, 74, 93, 27, 31], ⟨26, true, (9087/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [31, 33, 73, 75, 20, 79, 16], ⟨126, true, (42587/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [52, 65, 3, 44, 25, 69, 5], ⟨467, true, (64577/500000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (64577/500000)⟩, ⟨126, true, (42587/250000)⟩, ⟨26, true, (9087/62500)⟩, ⟨456, true, (74661/500000)⟩, ⟨368, true, (123157/1000000)⟩, ⟨236, true, (99219/1000000)⟩, ⟨478, true, (13039/100000)⟩, ⟨267, true, (55727/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [53, 66, 4, 45, 25, 9, 17], ⟨469, true, (177037/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [53, 13, 75, 5, 49, 30, 88], ⟨16, true, (169743/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 70, 72, 34, 32, 33, 97], ⟨27, true, (150609/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 71, 73, 35, 14, 97, 51], ⟨37, true, (81367/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 72, 74, 36, 85, 14], ⟨127, true, (16103/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 73, 75, 37, 60, 13], ⟨347, false, (523781/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [56, 71, 20, 76, 99, 4, 34], ⟨67, true, (74523/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 72, 21, 77, 76, 73, 19], ⟨678, true, (12901/125000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (12901/125000)⟩, ⟨67, true, (74523/500000)⟩, ⟨347, false, (523781/1000000)⟩, ⟨127, true, (16103/125000)⟩, ⟨37, true, (81367/250000)⟩, ⟨27, true, (150609/1000000)⟩, ⟨16, true, (169743/1000000)⟩, ⟨469, true, (177037/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [47, 72, 73, 55, 31, 11, 79], ⟨457, true, (37371/250000)⟩⟩, ⟨.polynomial 31, [39, 67], ⟨25, true, (51877/250000)⟩⟩, ⟨.polynomial 33, [12, 103, 90], ⟨24, true, (5178/15625)⟩⟩, ⟨.polynomial 0, [7, 96, 84], ⟨39, true, (127867/250000)⟩⟩, ⟨.polynomial 34, [10, 98, 78], ⟨18, true, (355743/1000000)⟩⟩, ⟨.polynomial 35, [6, 98, 77], ⟨69, true, (167523/500000)⟩⟩, ⟨.polynomial 36, [94, 93, 17], ⟨245, true, (167661/500000)⟩⟩, ⟨.polynomial 37, [28, 10, 83], ⟨125, true, (67427/200000)⟩⟩]
def state39 : List Endpoint := [⟨125, true, (67427/200000)⟩, ⟨245, true, (167661/500000)⟩, ⟨69, true, (167523/500000)⟩, ⟨18, true, (355743/1000000)⟩, ⟨39, true, (127867/250000)⟩, ⟨24, true, (5178/15625)⟩, ⟨25, true, (51877/250000)⟩, ⟨457, true, (37371/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨125, true, (67427/200000)⟩, ⟨245, true, (167661/500000)⟩, ⟨69, true, (167523/500000)⟩, ⟨18, true, (355743/1000000)⟩, ⟨39, true, (127867/250000)⟩, ⟨24, true, (5178/15625)⟩, ⟨25, true, (51877/250000)⟩, ⟨457, true, (37371/250000)⟩, ⟨678, true, (12901/125000)⟩, ⟨347, false, (523781/1000000)⟩, ⟨27, true, (150609/1000000)⟩, ⟨469, true, (177037/1000000)⟩, ⟨467, true, (64577/500000)⟩, ⟨126, true, (42587/250000)⟩, ⟨26, true, (9087/62500)⟩, ⟨368, true, (123157/1000000)⟩, ⟨236, true, (99219/1000000)⟩, ⟨478, true, (13039/100000)⟩, ⟨267, true, (55727/500000)⟩, ⟨134, false, (41537/62500)⟩, ⟨149, true, (294561/1000000)⟩, ⟨689, true, (15339/100000)⟩, ⟨489, true, (54997/500000)⟩, ⟨14, true, (49319/200000)⟩, ⟨169, false, (245927/500000)⟩, ⟨136, true, (22931/200000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨249, false, (109503/125000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨14, false, (75011/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 28, 33, 35, 55, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [56, 54, 12], ⟨347, true, (157577/500000)⟩⟩, ⟨.polynomial 39, [57, 54, 12], ⟨349, true, (363037/1000000)⟩⟩, ⟨.polynomial 40, [27, 17, 47], ⟨138, true, (82703/250000)⟩⟩, ⟨.polynomial 41, [57, 18, 11], ⟨378, true, (63873/200000)⟩⟩, ⟨.polynomial 42, [19, 57, 25], ⟨389, true, (369547/1000000)⟩⟩, ⟨.polynomial 43, [12, 54, 52], ⟨145, true, (83871/250000)⟩⟩, ⟨.polynomial 45, [81, 3, 34, 67, 48], ⟨123, true, (104919/1000000)⟩⟩, ⟨.polynomial 47, [82, 2, 11, 68, 49], ⟨239, true, (151581/1000000)⟩⟩]
def state40 : List Endpoint := [⟨239, true, (151581/1000000)⟩, ⟨123, true, (104919/1000000)⟩, ⟨145, true, (83871/250000)⟩, ⟨389, true, (369547/1000000)⟩, ⟨378, true, (63873/200000)⟩, ⟨138, true, (82703/250000)⟩, ⟨349, true, (363037/1000000)⟩, ⟨347, true, (157577/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 57, [31, 59, 79, 2, 49], ⟨148, true, (21111/125000)⟩⟩, ⟨.polynomial 48, [37, 3, 79, 66, 43], ⟨14, true, (12331/50000)⟩⟩, ⟨.polynomial 5, [70, 57, 10, 59, 41], ⟨127, true, (128829/1000000)⟩⟩, ⟨.polynomial 49, [64, 16, 13, 73, 15, 70, 48], ⟨36, true, (15631/125000)⟩⟩, ⟨.polynomial 58, [29, 28, 8, 71, 67, 30, 21], ⟨268, true, (101193/1000000)⟩⟩, ⟨.polynomial 51, [12, 59, 65, 7, 11, 60, 47], ⟨479, true, (4343/40000)⟩⟩, ⟨.polynomial 17, [19, 61, 74, 83, 88, 21, 54], ⟨257, true, (115371/1000000)⟩⟩, ⟨.polynomial 53, [35, 30, 44, 63, 13, 60, 34], ⟨689, true, (38369/250000)⟩⟩]
def state41 : List Endpoint := [⟨689, true, (38369/250000)⟩, ⟨257, true, (115371/1000000)⟩, ⟨479, true, (4343/40000)⟩, ⟨268, true, (101193/1000000)⟩, ⟨36, true, (15631/125000)⟩, ⟨127, true, (128829/1000000)⟩, ⟨14, true, (12331/50000)⟩, ⟨148, true, (21111/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [4, 88, 72], ⟨34, true, (38881/125000)⟩⟩, ⟨.polynomial 24, [2, 6, 64], ⟨125, true, (843/2500)⟩⟩, ⟨.polynomial 56, [67, 4, 62], ⟨149, true, (11783/40000)⟩⟩, ⟨.polynomial 30, [13], ⟨134, false, (166129/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 67, 87, 89, 34, 78, 33], ⟨267, true, (4461/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [60, 68, 88, 90, 92, 72, 12], ⟨478, true, (26079/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [60, 6, 24, 87, 97, 83, 14], ⟨236, true, (3969/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [49, 35, 2, 82, 84, 78, 19], ⟨368, true, (123169/1000000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (123169/1000000)⟩, ⟨236, true, (3969/40000)⟩, ⟨478, true, (26079/200000)⟩, ⟨267, true, (4461/40000)⟩, ⟨134, false, (166129/250000)⟩, ⟨149, true, (11783/40000)⟩, ⟨125, true, (843/2500)⟩, ⟨34, true, (38881/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [60, 69, 11, 37, 25, 18, 75], ⟨456, true, (239/1600)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [34, 37, 79, 81, 100, 30, 35], ⟨26, true, (36389/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [35, 38, 80, 82, 19, 86, 15], ⟨126, true, (85189/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [60, 72, 3, 52, 26, 76, 5], ⟨467, true, (32289/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [61, 73, 4, 53, 26, 9, 50], ⟨469, true, (22131/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [61, 13, 82, 5, 57, 32, 95], ⟨16, true, (21223/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [61, 77, 79, 37, 35, 36, 104], ⟨27, true, (75391/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 78, 80, 38, 14, 104, 59], ⟨37, true, (325477/1000000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (325477/1000000)⟩, ⟨27, true, (75391/500000)⟩, ⟨16, true, (21223/125000)⟩, ⟨469, true, (22131/125000)⟩, ⟨467, true, (32289/250000)⟩, ⟨126, true, (85189/500000)⟩, ⟨26, true, (36389/250000)⟩, ⟨456, true, (239/1600)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨37, true, (325477/1000000)⟩, ⟨27, true, (75391/500000)⟩, ⟨16, true, (21223/125000)⟩, ⟨469, true, (22131/125000)⟩, ⟨467, true, (32289/250000)⟩, ⟨126, true, (85189/500000)⟩, ⟨26, true, (36389/250000)⟩, ⟨456, true, (239/1600)⟩, ⟨368, true, (123169/1000000)⟩, ⟨236, true, (3969/40000)⟩, ⟨478, true, (26079/200000)⟩, ⟨267, true, (4461/40000)⟩, ⟨134, false, (166129/250000)⟩, ⟨149, true, (11783/40000)⟩, ⟨125, true, (843/2500)⟩, ⟨689, true, (38369/250000)⟩, ⟨257, true, (115371/1000000)⟩, ⟨479, true, (4343/40000)⟩, ⟨14, true, (12331/50000)⟩, ⟨145, true, (83871/250000)⟩, ⟨69, true, (167523/500000)⟩, ⟨457, true, (37371/250000)⟩, ⟨489, true, (54997/500000)⟩, ⟨169, false, (245927/500000)⟩, ⟨136, true, (22931/200000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 26, 34, 39, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [30, 44, 46, 21, 56, 14], ⟨127, true, (128839/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [31, 45, 47, 22, 35, 13], ⟨347, false, (52373/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [31, 43, 19, 48, 68, 4, 22], ⟨67, true, (149069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [32, 44, 20, 49, 48, 45, 18], ⟨678, true, (51611/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [27, 44, 45, 30, 23, 11, 51], ⟨457, true, (37377/250000)⟩⟩, ⟨.polynomial 33, [11, 71, 60], ⟨24, true, (82889/250000)⟩⟩, ⟨.polynomial 0, [6, 65, 55], ⟨39, true, (511477/1000000)⟩⟩, ⟨.polynomial 34, [9, 67, 49], ⟨18, true, (44473/125000)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (44473/125000)⟩, ⟨39, true, (511477/1000000)⟩, ⟨24, true, (82889/250000)⟩, ⟨457, true, (37377/250000)⟩, ⟨678, true, (51611/500000)⟩, ⟨67, true, (149069/1000000)⟩, ⟨347, false, (52373/100000)⟩, ⟨127, true, (128839/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [5, 67, 48], ⟨69, true, (335069/1000000)⟩⟩, ⟨.polynomial 36, [64, 63, 16], ⟨245, true, (2683/8000)⟩⟩, ⟨.polynomial 37, [26, 9, 54], ⟨125, true, (33721/100000)⟩⟩, ⟨.polynomial 38, [64, 62, 15], ⟨347, true, (78789/250000)⟩⟩, ⟨.polynomial 39, [65, 62, 15], ⟨349, true, (45381/125000)⟩⟩, ⟨.polynomial 40, [37, 21, 55], ⟨138, true, (41353/125000)⟩⟩, ⟨.polynomial 41, [65, 22, 10], ⟨378, true, (319391/1000000)⟩⟩, ⟨.polynomial 42, [23, 65, 30], ⟨389, true, (73929/200000)⟩⟩]
def state45 : List Endpoint := [⟨389, true, (73929/200000)⟩, ⟨378, true, (319391/1000000)⟩, ⟨138, true, (41353/125000)⟩, ⟨349, true, (45381/125000)⟩, ⟨347, true, (78789/250000)⟩, ⟨125, true, (33721/100000)⟩, ⟨245, true, (2683/8000)⟩, ⟨69, true, (335069/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 43, [11, 62, 60], ⟨145, true, (83877/250000)⟩⟩, ⟨.polynomial 45, [85, 3, 44, 74, 56], ⟨123, true, (52461/500000)⟩⟩, ⟨.polynomial 47, [86, 2, 11, 75, 57], ⟨239, true, (151599/1000000)⟩⟩, ⟨.polynomial 57, [37, 67, 84, 2, 57], ⟨148, true, (84451/500000)⟩⟩, ⟨.polynomial 5, [76, 64, 9, 66, 50], ⟨127, true, (128841/1000000)⟩⟩, ⟨.polynomial 58, [31, 30, 6, 76, 73, 32, 19], ⟨268, true, (101223/1000000)⟩⟩, ⟨.polynomial 51, [10, 65, 71, 5, 9, 66, 55], ⟨479, true, (108579/1000000)⟩⟩, ⟨.polynomial 53, [36, 31, 51, 68, 10, 65, 35], ⟨689, true, (153503/1000000)⟩⟩]
def state46 : List Endpoint := [⟨689, true, (153503/1000000)⟩, ⟨479, true, (108579/1000000)⟩, ⟨268, true, (101223/1000000)⟩, ⟨127, true, (128841/1000000)⟩, ⟨148, true, (84451/500000)⟩, ⟨239, true, (151599/1000000)⟩, ⟨123, true, (52461/500000)⟩, ⟨145, true, (83877/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [70, 1, 65], ⟨149, true, (294579/1000000)⟩⟩, ⟨.polynomial 30, [8], ⟨134, false, (166123/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 70, 88, 90, 32, 80, 31], ⟨267, true, (111553/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [64, 71, 89, 91, 92, 75, 7], ⟨478, true, (130397/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [64, 4, 19, 88, 96, 85, 9], ⟨236, true, (99227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 33, 2, 84, 86, 81, 14], ⟨368, true, (30793/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [65, 72, 8, 35, 20, 13, 78], ⟨456, true, (149393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [29, 35, 82, 84, 99, 25, 32], ⟨26, true, (145621/1000000)⟩⟩]
def state47 : List Endpoint := [⟨26, true, (145621/1000000)⟩, ⟨456, true, (149393/1000000)⟩, ⟨368, true, (30793/250000)⟩, ⟨236, true, (99227/1000000)⟩, ⟨478, true, (130397/1000000)⟩, ⟨267, true, (111553/1000000)⟩, ⟨134, false, (166123/250000)⟩, ⟨149, true, (294579/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨26, true, (145621/1000000)⟩, ⟨456, true, (149393/1000000)⟩, ⟨368, true, (30793/250000)⟩, ⟨236, true, (99227/1000000)⟩, ⟨478, true, (130397/1000000)⟩, ⟨267, true, (111553/1000000)⟩, ⟨134, false, (166123/250000)⟩, ⟨149, true, (294579/1000000)⟩, ⟨689, true, (153503/1000000)⟩, ⟨479, true, (108579/1000000)⟩, ⟨127, true, (128841/1000000)⟩, ⟨123, true, (52461/500000)⟩, ⟨145, true, (83877/250000)⟩, ⟨349, true, (45381/125000)⟩, ⟨347, true, (78789/250000)⟩, ⟨69, true, (335069/1000000)⟩, ⟨18, true, (44473/125000)⟩, ⟨457, true, (37377/250000)⟩, ⟨347, false, (52373/100000)⟩, ⟨467, true, (32289/250000)⟩, ⟨489, true, (54997/500000)⟩, ⟨169, false, (245927/500000)⟩, ⟨136, true, (22931/200000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (10739/31250)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434131/500000)⟩, ⟨345, false, (469189/1000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 19, 20, 23, 24, 27, 30, 36, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [18, 19, 46, 48, 11, 51, 10], ⟨126, true, (42597/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [31, 38, 3, 23, 14, 8, 21], ⟨469, true, (177051/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [31, 10, 47, 4, 27, 18, 58], ⟨16, true, (169797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [31, 42, 44, 20, 35, 9], ⟨347, false, (523713/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [31, 40, 13, 45, 65, 1, 19], ⟨67, true, (37269/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [32, 41, 14, 46, 45, 42, 13], ⟨678, true, (103227/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [27, 41, 42, 30, 18, 7, 48], ⟨457, true, (37379/250000)⟩⟩, ⟨.polynomial 34, [4, 62, 44], ⟨18, true, (355797/1000000)⟩⟩]
def state48 : List Endpoint := [⟨18, true, (355797/1000000)⟩, ⟨457, true, (37379/250000)⟩, ⟨678, true, (103227/1000000)⟩, ⟨67, true, (37269/250000)⟩, ⟨347, false, (523713/1000000)⟩, ⟨16, true, (169797/1000000)⟩, ⟨469, true, (177051/1000000)⟩, ⟨126, true, (42597/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 35, [3, 62, 43], ⟨69, true, (83769/250000)⟩⟩, ⟨.polynomial 36, [59, 58, 10], ⟨245, true, (335393/1000000)⟩⟩, ⟨.polynomial 39, [58, 55, 8], ⟨349, true, (363051/1000000)⟩⟩, ⟨.polynomial 41, [57, 13, 5], ⟨378, true, (319399/1000000)⟩⟩, ⟨.polynomial 43, [5, 53, 51], ⟨145, true, (83879/250000)⟩⟩, ⟨.polynomial 58, [17, 16, 1, 63, 60, 18, 9], ⟨268, true, (101233/1000000)⟩⟩, ⟨.polynomial 51, [28, 52, 58, 1, 3, 53, 45], ⟨479, true, (5429/50000)⟩⟩, ⟨.polynomial 53, [22, 17, 41, 55, 4, 52, 21], ⟨689, true, (153511/1000000)⟩⟩]
def state49 : List Endpoint := [⟨689, true, (153511/1000000)⟩, ⟨479, true, (5429/50000)⟩, ⟨268, true, (101233/1000000)⟩, ⟨145, true, (83879/250000)⟩, ⟨378, true, (319399/1000000)⟩, ⟨349, true, (363051/1000000)⟩, ⟨245, true, (335393/1000000)⟩, ⟨69, true, (83769/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨689, true, (153511/1000000)⟩, ⟨479, true, (5429/50000)⟩, ⟨268, true, (101233/1000000)⟩, ⟨145, true, (83879/250000)⟩, ⟨378, true, (319399/1000000)⟩, ⟨245, true, (335393/1000000)⟩, ⟨69, true, (83769/250000)⟩, ⟨18, true, (355797/1000000)⟩, ⟨126, true, (42597/250000)⟩, ⟨26, true, (145621/1000000)⟩, ⟨467, true, (32289/250000)⟩, ⟨169, false, (245927/500000)⟩, ⟨247, false, (348897/500000)⟩, ⟨167, true, (100681/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨15, false, (32564600441/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 6, 7, 8, 15, 16, 35, 37, 39, 40, 41, 43, 45, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 61, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [18, 22, 36, 38, 9, 29, 8], ⟨267, true, (27891/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [13, 11, 0, 31, 32, 29, 5], ⟨368, true, (123173/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [19, 23, 4, 10, 7, 5, 28], ⟨456, true, (149399/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [19, 3, 30, 1, 17, 10, 38], ⟨16, true, (169801/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [19, 24, 5, 28, 44, 0, 10], ⟨67, true, (74539/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 24, 25, 18, 8, 2, 30], ⟨457, true, (74759/500000)⟩⟩, ⟨.polynomial 34, [2, 40, 27], ⟨18, true, (355801/1000000)⟩⟩, ⟨.polynomial 35, [2, 40, 26], ⟨69, true, (167539/500000)⟩⟩]
def state50 : List Endpoint := [⟨69, true, (167539/500000)⟩, ⟨18, true, (355801/1000000)⟩, ⟨457, true, (74759/500000)⟩, ⟨67, true, (74539/500000)⟩, ⟨16, true, (169801/1000000)⟩, ⟨456, true, (149399/1000000)⟩, ⟨368, true, (123173/1000000)⟩, ⟨267, true, (27891/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨69, true, (167539/500000)⟩, ⟨18, true, (355801/1000000)⟩, ⟨457, true, (74759/500000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 29, 30, 31, 32, 36, 39, 40, 41, 42, 43, 45, 47, 49, 50] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 43, [2, 6, 4], ⟨145, true, (167759/500000)⟩⟩, ⟨.polynomial 30, [0], ⟨134, false, (332241/500000)⟩⟩]
def state51 : List Endpoint := [⟨134, false, (332241/500000)⟩, ⟨145, true, (167759/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-355801/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((332241/500000),[])]
def factor4 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-167539/500000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation18
def factor18 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation19
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor20 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (355801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((355801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (332241/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((332241/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (167539/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((167539/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation19.terms (by simpa [CoordinateRelation19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((25019/200000),(464511/1000000)), ((62013/500000),(550009/1000000)), ((132731/250000),(433723/500000)), ((42467/100000),(413341/500000)), ((132731/250000),(433723/500000)), ((7514/15625),(174981/200000)), ((91399/250000),(433723/500000)), ((26321/125000),(6623/10000)), ((33083/200000),(281959/500000)), ((271091/500000),(85721/100000)), ((793223/1000000),1), ((62543/500000),(547753/1000000)), ((62013/500000),(68571/125000)), ((81909/100000),1)]

def box0 : Box := [((62471/500000),(93007/200000)), ((15497/125000),(552289/1000000)), ((530811/1000000),(434131/500000)), ((84929/200000),(826891/1000000)), ((530811/1000000),(434131/500000)), ((480743/1000000),(218763/250000)), ((91023/250000),(867511/1000000)), ((26287/125000),(664427/1000000)), ((165363/1000000),(564663/1000000)), ((271033/500000),(107239/125000)), ((396543/500000),1), ((31237/250000),(551893/1000000)), ((15497/125000),(274713/500000)), ((409469/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(551893/1000000)⟩, ⟨1,5,true,(480743/1000000)⟩, ⟨2,12,false,(274713/500000)⟩, ⟨3,3,false,(826891/1000000)⟩, ⟨4,6,false,(867511/1000000)⟩, ⟨5,9,false,(107239/125000)⟩, ⟨6,9,true,(271033/500000)⟩, ⟨7,7,true,(26287/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62471/500000),(93007/200000)), ((124003/1000000),(552289/1000000)), ((530811/1000000),(867511/1000000)), ((84929/200000),(826891/1000000)), ((530811/1000000),(867511/1000000)), ((480743/1000000),(437461/500000)), ((364729/1000000),(867511/1000000)), ((26287/125000),(664187/1000000)), ((1323/8000),(564663/1000000)), ((271033/500000),(107239/125000)), ((396543/500000),1), ((31237/250000),(551893/1000000)), ((124003/1000000),(274713/500000)), ((409469/500000),1)]
def cutGroup1 : List Cut := [⟨8,8,true,(1323/8000)⟩, ⟨9,6,true,(364729/1000000)⟩, ⟨10,7,false,(664187/1000000)⟩, ⟨11,2,false,(867511/1000000)⟩, ⟨12,4,false,(867511/1000000)⟩, ⟨13,5,false,(437461/500000)⟩, ⟨14,12,true,(124003/1000000)⟩, ⟨15,1,true,(124003/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62541/500000),(464549/1000000)), ((62013/500000),(550123/1000000)), ((530833/1000000),(867511/1000000)), ((212329/500000),(826891/1000000)), ((530833/1000000),(867511/1000000)), ((480743/1000000),(437461/500000)), ((364729/1000000),(867511/1000000)), ((26287/125000),(664187/1000000)), ((1323/8000),(112929/200000)), ((271033/500000),(107239/125000)), ((396543/500000),1), ((31237/250000),(551893/1000000)), ((124003/1000000),(274713/500000)), ((409469/500000),1)]
def cutGroup2 : List Cut := [⟨16,1,false,(550123/1000000)⟩, ⟨16,3,true,(212329/500000)⟩, ⟨17,0,false,(464549/1000000)⟩, ⟨17,4,true,(530833/1000000)⟩, ⟨18,8,false,(112929/200000)⟩, ⟨19,2,true,(530833/1000000)⟩, ⟨20,0,true,(62541/500000)⟩, ⟨21,1,true,(62013/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62541/500000),(464549/1000000)), ((62013/500000),(550123/1000000)), ((530833/1000000),(173497/200000)), ((212329/500000),(826891/1000000)), ((530833/1000000),(867511/1000000)), ((480883/1000000),(437461/500000)), ((364729/1000000),(867511/1000000)), ((26287/125000),(664187/1000000)), ((1323/8000),(112929/200000)), ((271033/500000),(107239/125000)), ((793133/1000000),1), ((62543/500000),(547891/1000000)), ((62013/500000),(34289/62500)), ((12797/15625),1)]
def cutGroup3 : List Cut := [⟨0,11,false,(547891/1000000)⟩, ⟨22,10,true,(793133/1000000)⟩, ⟨22,13,true,(12797/15625)⟩, ⟨1,5,true,(480883/1000000)⟩, ⟨2,12,false,(34289/62500)⟩, ⟨23,12,true,(62013/500000)⟩, ⟨24,11,true,(62543/500000)⟩, ⟨25,2,false,(173497/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62541/500000),(464549/1000000)), ((62013/500000),(550123/1000000)), ((530833/1000000),(173497/200000)), ((212329/500000),(826753/1000000)), ((530833/1000000),(867511/1000000)), ((480883/1000000),(437461/500000)), ((182759/500000),(867459/1000000)), ((21053/100000),(662387/1000000)), ((33083/200000),(112929/200000)), ((108427/200000),(85787/100000)), ((793133/1000000),1), ((62543/500000),(547891/1000000)), ((62013/500000),(34289/62500)), ((12797/15625),1)]
def cutGroup4 : List Cut := [⟨3,3,false,(826753/1000000)⟩, ⟨4,6,false,(867459/1000000)⟩, ⟨5,9,false,(85787/100000)⟩, ⟨6,9,true,(108427/200000)⟩, ⟨7,7,true,(21053/100000)⟩, ⟨8,8,true,(33083/200000)⟩, ⟨9,6,true,(182759/500000)⟩, ⟨10,7,false,(662387/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62541/500000),(464511/1000000)), ((62013/500000),(550047/1000000)), ((530833/1000000),(867459/1000000)), ((42467/100000),(826753/1000000)), ((132731/250000),(867459/1000000)), ((480883/1000000),(174981/200000)), ((182759/500000),(867459/1000000)), ((21053/100000),(662387/1000000)), ((33083/200000),(112929/200000)), ((108427/200000),(85787/100000)), ((793133/1000000),1), ((62543/500000),(547891/1000000)), ((62013/500000),(34289/62500)), ((12797/15625),1)]
def cutGroup5 : List Cut := [⟨26,4,false,(173497/200000)⟩, ⟨11,2,false,(867459/1000000)⟩, ⟨12,4,false,(867459/1000000)⟩, ⟨13,5,false,(174981/200000)⟩, ⟨16,1,false,(550047/1000000)⟩, ⟨16,3,true,(42467/100000)⟩, ⟨17,0,false,(464511/1000000)⟩, ⟨17,4,true,(132731/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25019/200000),(464511/1000000)), ((62013/500000),(550047/1000000)), ((132731/250000),(867459/1000000)), ((42467/100000),(826753/1000000)), ((132731/250000),(867459/1000000)), ((7514/15625),(174981/200000)), ((182759/500000),(867459/1000000)), ((21053/100000),(662387/1000000)), ((33083/200000),(564037/1000000)), ((108427/200000),(85787/100000)), ((793223/1000000),1), ((62543/500000),(547753/1000000)), ((62013/500000),(68571/125000)), ((81909/100000),1)]
def cutGroup6 : List Cut := [⟨18,8,false,(564037/1000000)⟩, ⟨19,2,true,(132731/250000)⟩, ⟨20,0,true,(25019/200000)⟩, ⟨0,11,false,(547753/1000000)⟩, ⟨22,10,true,(793223/1000000)⟩, ⟨22,13,true,(81909/100000)⟩, ⟨1,5,true,(7514/15625)⟩, ⟨2,12,false,(68571/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25019/200000),(464511/1000000)), ((62013/500000),(550047/1000000)), ((132731/250000),(433723/500000)), ((42467/100000),(413341/500000)), ((132731/250000),(867459/1000000)), ((7514/15625),(174981/200000)), ((91399/250000),(433723/500000)), ((26321/125000),(6623/10000)), ((33083/200000),(564037/1000000)), ((271091/500000),(85721/100000)), ((793223/1000000),1), ((62543/500000),(547753/1000000)), ((62013/500000),(68571/125000)), ((81909/100000),1)]
def cutGroup7 : List Cut := [⟨3,3,false,(413341/500000)⟩, ⟨4,6,false,(433723/500000)⟩, ⟨5,9,false,(85721/100000)⟩, ⟨6,9,true,(271091/500000)⟩, ⟨7,7,true,(26321/125000)⟩, ⟨9,6,true,(91399/250000)⟩, ⟨10,7,false,(6623/10000)⟩, ⟨11,2,false,(433723/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨12,4,false,(433723/500000)⟩, ⟨16,1,false,(550009/1000000)⟩, ⟨18,8,false,(281959/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact coordinate_bounds p hbox hs hstate51


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((25229238011/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-118074485069/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2048583821/50000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-14668761477/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-27821634231/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((45529560653/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9569558483/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-60937202589/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((16497/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-4293380847/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht10 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨158, false, (41387498063/50000000000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (117269/250000)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨289, false, (437987/500000)⟩, ⟨129, false, (8583062951/15625000000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨125, false, (165547243697/200000000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨247, false, (73331700591/100000000000)⟩, ⟨124, false, (434462047101/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (15364298311/25000000000)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨18, false, (74981/100000)⟩, ⟨59, false, (6504218751/10000000000)⟩, ⟨58, false, (437456403507/500000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨49, false, (16754998221/20000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨34, false, (389337392633/500000000000)⟩, ⟨29, false, (109965747621/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (132731/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨345, true, (66277/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2497668911/7812500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (110662607367/500000000000)⟩, ⟨37, true, (118074485069/1000000000000)⟩, ⟨35, true, (132731/250000)⟩, ⟨34, true, (2841465573/10000000000)⟩, ⟨29, true, (5079422817/50000000000)⟩, ⟨28, true, (6201455069/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17492690531/100000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (41387498063/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((41387498063/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (34371736523/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((34371736523/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141969254699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141969254699/250000000000))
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
    cap_seed hs (3,5,8) false (117269/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((117269/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (433723/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((433723/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (117269/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((117269/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (437987/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((437987/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (8583062951/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((8583062951/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (26072801439/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((26072801439/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (165547243697/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((165547243697/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437987/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437987/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (73331700591/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((73331700591/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (434462047101/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((434462047101/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (15364298311/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((15364298311/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (109363742139/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109363742139/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (74981/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((74981/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (6504218751/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((6504218751/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (437456403507/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((437456403507/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (32520984263/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((32520984263/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (16754998221/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((16754998221/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (74981/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((74981/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (134179734983/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((134179734983/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (389337392633/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((389337392633/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (109965747621/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((109965747621/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (132731/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-132731/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (108030745301/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-108030745301/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (66277/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-66277/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (2497668911/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-2497668911/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (224985596983/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-224985596983/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (110662607367/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-110662607367/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (118074485069/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-118074485069/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (132731/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-132731/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (2841465573/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2841465573/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5079422817/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5079422817/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (6201455069/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-6201455069/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (17492690531/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-17492690531/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 1 0 4 8 9
def clause : Clause := [[(-1,[48, 159]), (-1,[489, 15]), (-1,[89, 145]), (1,[49, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 75, 52], ⟨39, true, (152037/500000)⟩⟩, ⟨.polynomial 1, [19, 77, 31], ⟨69, false, (68891/100000)⟩⟩, ⟨.polynomial 2, [97, 84, 94, 89, 31], ⟨13, true, (109163/1000000)⟩⟩, ⟨.polynomial 3, [65, 51, 62, 54, 11], ⟨148, true, (35247/250000)⟩⟩, ⟨.polynomial 4, [91, 46, 85, 62, 26], ⟨357, true, (151827/1000000)⟩⟩, ⟨.polynomial 5, [73, 47, 71, 51, 7], ⟨127, true, (126047/1000000)⟩⟩, ⟨.polynomial 6, [68, 48, 64, 52, 8], ⟨137, true, (39429/250000)⟩⟩, ⟨.polynomial 7, [90, 45, 81, 55, 28], ⟨489, true, (51713/500000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (51713/500000)⟩, ⟨137, true, (39429/250000)⟩, ⟨127, true, (126047/1000000)⟩, ⟨357, true, (151827/1000000)⟩, ⟨148, true, (35247/250000)⟩, ⟨13, true, (109163/1000000)⟩, ⟨69, false, (68891/100000)⟩, ⟨39, true, (152037/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 41, 82, 44, 27], ⟨689, true, (60341/500000)⟩⟩, ⟨.polynomial 9, [89, 1, 83, 56, 32], ⟨589, true, (55743/500000)⟩⟩, ⟨.polynomial 10, [85, 1, 84, 41, 8], ⟨789, true, (54989/500000)⟩⟩, ⟨.polynomial 11, [46, 84, 65, 79, 68, 78, 24], ⟨136, true, (107013/1000000)⟩⟩, ⟨.polynomial 12, [102, 66, 86, 83, 101, 67, 21], ⟨36, true, (94999/1000000)⟩⟩, ⟨.polynomial 13, [49, 12, 89, 70, 91, 67, 16], ⟨16, true, (3631/31250)⟩⟩, ⟨.polynomial 14, [4, 98, 88, 64, 94, 58, 35], ⟨469, true, (28819/250000)⟩⟩, ⟨.polynomial 15, [102, 61, 97, 75, 12, 64, 22], ⟨47, true, (3959/25000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (3959/25000)⟩, ⟨469, true, (28819/250000)⟩, ⟨16, true, (3631/31250)⟩, ⟨36, true, (94999/1000000)⟩, ⟨136, true, (107013/1000000)⟩, ⟨789, true, (54989/500000)⟩, ⟨589, true, (55743/500000)⟩, ⟨689, true, (60341/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [99, 57, 8, 98, 90, 67, 16], ⟨49, true, (2401/8000)⟩⟩, ⟨.polynomial 17, [111, 59, 85, 98, 109, 66, 41], ⟨257, true, (2039/20000)⟩⟩, ⟨.polynomial 18, [101, 53, 10, 4, 1, 54, 36], ⟨146, true, (8413/62500)⟩⟩, ⟨.polynomial 19, [102, 53, 11, 98, 93, 65, 42], ⟨178, true, (23899/200000)⟩⟩, ⟨.polynomial 20, [107, 57, 102, 76, 17, 60, 27], ⟨67, true, (12317/125000)⟩⟩, ⟨.polynomial 21, [5, 96, 64], ⟨49, true, (8609/25000)⟩⟩, ⟨.polynomial 22, [8, 98, 58], ⟨18, true, (18887/62500)⟩⟩, ⟨.polynomial 23, [2, 98, 54], ⟨69, true, (35567/125000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (35567/125000)⟩, ⟨18, true, (18887/62500)⟩, ⟨49, true, (8609/25000)⟩, ⟨67, true, (12317/125000)⟩, ⟨178, true, (23899/200000)⟩, ⟨146, true, (8413/62500)⟩, ⟨257, true, (2039/20000)⟩, ⟨49, true, (2401/8000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 18, 66], ⟨125, true, (320997/1000000)⟩⟩, ⟨.polynomial 25, [86, 79, 10], ⟨349, true, (75319/250000)⟩⟩, ⟨.polynomial 26, [19, 78, 60], ⟨139, true, (85929/250000)⟩⟩, ⟨.polynomial 27, [7, 61, 16], ⟨189, true, (322473/1000000)⟩⟩, ⟨.polynomial 28, [4, 56], ⟨269, true, (131607/1000000)⟩⟩, ⟨.polynomial 29, [111], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 30, [81], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [58, 92, 115, 18, 110, 24, 77], ⟨167, true, (100729/1000000)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (100729/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨269, true, (131607/1000000)⟩, ⟨189, true, (322473/1000000)⟩, ⟨139, true, (85929/250000)⟩, ⟨349, true, (75319/250000)⟩, ⟨125, true, (320997/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [54, 74, 111, 113, 126, 101, 100], ⟨247, true, (151723/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [55, 75, 112, 114, 116, 81, 29], ⟨478, true, (15807/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [54, 73, 109, 115, 125, 99, 5], ⟨267, true, (2463/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [54, 71, 111, 21, 120, 86, 83], ⟨456, true, (65993/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [55, 72, 112, 22, 20, 82, 2], ⟨467, true, (106291/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [56, 73, 113, 23, 111, 9], ⟨689, true, (63037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [54, 2, 103, 105, 106, 13], ⟨126, true, (103913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [54, 20, 0, 106, 49, 40], ⟨169, false, (49099/100000)⟩⟩]
def state4 : List Endpoint := [⟨169, false, (49099/100000)⟩, ⟨126, true, (103913/1000000)⟩, ⟨689, true, (63037/500000)⟩, ⟨467, true, (106291/1000000)⟩, ⟨456, true, (65993/500000)⟩, ⟨267, true, (2463/25000)⟩, ⟨478, true, (15807/125000)⟩, ⟨247, true, (151723/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, false, (49099/100000)⟩, ⟨126, true, (103913/1000000)⟩, ⟨689, true, (63037/500000)⟩, ⟨467, true, (106291/1000000)⟩, ⟨267, true, (2463/25000)⟩, ⟨478, true, (15807/125000)⟩, ⟨247, true, (151723/500000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨349, true, (75319/250000)⟩, ⟨125, true, (320997/1000000)⟩, ⟨69, true, (35567/125000)⟩, ⟨18, true, (18887/62500)⟩, ⟨49, true, (8609/25000)⟩, ⟨146, true, (8413/62500)⟩, ⟨257, true, (2039/20000)⟩, ⟨136, true, (107013/1000000)⟩, ⟨589, true, (55743/500000)⟩, ⟨489, true, (51713/500000)⟩, ⟨137, true, (39429/250000)⟩, ⟨127, true, (126047/1000000)⟩, ⟨357, true, (151827/1000000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (117269/250000)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨129, false, (8583062951/15625000000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨125, false, (165547243697/200000000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨247, false, (73331700591/100000000000)⟩, ⟨124, false, (434462047101/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (15364298311/25000000000)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨18, false, (74981/100000)⟩, ⟨59, false, (6504218751/10000000000)⟩, ⟨58, false, (437456403507/500000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨49, false, (16754998221/20000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨29, false, (109965747621/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (132731/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨345, true, (66277/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨34, true, (2841465573/10000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17492690531/100000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 21, 22, 28, 30, 32, 33, 34, 35, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 71, 72, 74, 76, 79, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 127, 128, 132, 133, 134, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [36, 3, 4, 76, 79, 69, 65], ⟨368, true, (29147/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [35, 57, 23, 18, 40, 32, 9], ⟨347, false, (16767/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [35, 55, 76, 3, 80, 65, 64], ⟨456, true, (26893/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [36, 56, 77, 4, 9, 63, 8], ⟨467, true, (7539/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 20, 22, 75, 101, 100, 98], ⟨26, true, (60303/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [3, 1, 72, 76, 85, 82, 27], ⟨126, true, (147081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [36, 62, 27, 29, 35, 34], ⟨378, false, (575857/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [35, 60, 6, 25, 77, 67, 12], ⟨467, true, (61629/500000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (61629/500000)⟩, ⟨378, false, (575857/1000000)⟩, ⟨126, true, (147081/1000000)⟩, ⟨26, true, (60303/500000)⟩, ⟨467, true, (7539/62500)⟩, ⟨456, true, (26893/200000)⟩, ⟨347, false, (16767/25000)⟩, ⟨368, true, (29147/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [36, 61, 7, 26, 19, 67, 28], ⟨469, true, (159759/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [36, 61, 73, 30, 82, 72, 70], ⟨457, true, (617/5000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [3, 61, 9, 77, 19, 96, 24], ⟨16, true, (78411/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [36, 67, 71, 1, 107, 106, 105], ⟨27, true, (136877/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 68, 72, 2, 105, 104, 21], ⟨37, true, (321099/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [38, 69, 73, 3, 51, 50], ⟨247, false, (697321/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [39, 70, 74, 4, 91, 26], ⟨127, true, (126259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [40, 71, 75, 5, 46, 23], ⟨347, false, (561667/1000000)⟩⟩]
def state6 : List Endpoint := [⟨347, false, (561667/1000000)⟩, ⟨127, true, (126259/1000000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨37, true, (321099/1000000)⟩, ⟨27, true, (136877/1000000)⟩, ⟨16, true, (78411/500000)⟩, ⟨457, true, (617/5000)⟩, ⟨469, true, (159759/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [40, 68, 73, 76, 107, 5, 29], ⟨67, true, (68091/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [41, 69, 74, 77, 75, 70, 19], ⟨678, true, (98593/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [18, 68, 70, 25, 81, 15, 79], ⟨457, true, (34021/250000)⟩⟩, ⟨.polynomial 31, [109, 60], ⟨148, true, (20737/125000)⟩⟩, ⟨.polynomial 32, [15, 111, 96], ⟨24, true, (153303/500000)⟩⟩, ⟨.polynomial 0, [8, 104, 85], ⟨39, true, (507099/1000000)⟩⟩, ⟨.polynomial 33, [11, 106, 75], ⟨18, true, (171411/500000)⟩⟩, ⟨.polynomial 34, [6, 106, 73], ⟨69, true, (161091/500000)⟩⟩]
def state7 : List Endpoint := [⟨69, true, (161091/500000)⟩, ⟨18, true, (171411/500000)⟩, ⟨39, true, (507099/1000000)⟩, ⟨24, true, (153303/500000)⟩, ⟨148, true, (20737/125000)⟩, ⟨457, true, (34021/250000)⟩, ⟨678, true, (98593/1000000)⟩, ⟨67, true, (68091/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨69, true, (161091/500000)⟩, ⟨18, true, (171411/500000)⟩, ⟨39, true, (507099/1000000)⟩, ⟨24, true, (153303/500000)⟩, ⟨148, true, (20737/125000)⟩, ⟨457, true, (34021/250000)⟩, ⟨678, true, (98593/1000000)⟩, ⟨347, false, (561667/1000000)⟩, ⟨127, true, (126259/1000000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨37, true, (321099/1000000)⟩, ⟨27, true, (136877/1000000)⟩, ⟨469, true, (159759/1000000)⟩, ⟨467, true, (61629/500000)⟩, ⟨378, false, (575857/1000000)⟩, ⟨126, true, (147081/1000000)⟩, ⟨456, true, (26893/200000)⟩, ⟨368, true, (29147/250000)⟩, ⟨689, true, (63037/500000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨49, true, (8609/25000)⟩, ⟨257, true, (2039/20000)⟩, ⟨136, true, (107013/1000000)⟩, ⟨589, true, (55743/500000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨129, false, (8583062951/15625000000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (434462047101/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨59, false, (6504218751/10000000000)⟩, ⟨58, false, (437456403507/500000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨49, false, (16754998221/20000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨29, false, (109965747621/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (132731/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨345, true, (66277/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17492690531/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 21, 23, 26, 31, 32, 33, 34, 39, 41, 42, 43, 48, 49, 50, 52, 54, 55, 56, 57, 59, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [68, 67, 16], ⟨245, true, (64093/200000)⟩⟩, ⟨.polynomial 36, [25, 9, 53], ⟨125, true, (321209/1000000)⟩⟩, ⟨.polynomial 37, [65, 62, 15], ⟨347, true, (154629/500000)⟩⟩, ⟨.polynomial 38, [66, 62, 15], ⟨349, true, (345759/1000000)⟩⟩, ⟨.polynomial 39, [29, 21, 53], ⟨138, true, (316601/1000000)⟩⟩, ⟨.polynomial 40, [65, 22, 11], ⟨378, true, (308181/1000000)⟩⟩, ⟨.polynomial 41, [23, 65, 24], ⟨389, true, (167831/500000)⟩⟩, ⟨.polynomial 42, [12, 62, 59], ⟨145, true, (80521/250000)⟩⟩]
def state8 : List Endpoint := [⟨145, true, (80521/250000)⟩, ⟨389, true, (167831/500000)⟩, ⟨378, true, (308181/1000000)⟩, ⟨138, true, (316601/1000000)⟩, ⟨349, true, (345759/1000000)⟩, ⟨347, true, (154629/500000)⟩, ⟨125, true, (321209/1000000)⟩, ⟨245, true, (64093/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [27, 56, 55], ⟨169, true, (286729/1000000)⟩⟩, ⟨.polynomial 44, [94, 4, 30, 79, 54], ⟨123, true, (51601/500000)⟩⟩, ⟨.polynomial 45, [95, 4, 20, 80, 55], ⟨237, true, (54519/500000)⟩⟩, ⟨.polynomial 46, [96, 4, 13, 81, 56], ⟨239, true, (146029/1000000)⟩⟩, ⟨.polynomial 47, [33, 4, 91, 76, 43], ⟨14, true, (121289/500000)⟩⟩, ⟨.polynomial 5, [82, 65, 11, 68, 41], ⟨127, true, (63147/500000)⟩⟩, ⟨.polynomial 7, [94, 40, 86, 71, 54], ⟨489, true, (109321/1000000)⟩⟩, ⟨.polynomial 9, [92, 0, 87, 71, 57], ⟨589, true, (113449/1000000)⟩⟩]
def state9 : List Endpoint := [⟨589, true, (113449/1000000)⟩, ⟨489, true, (109321/1000000)⟩, ⟨127, true, (63147/500000)⟩, ⟨14, true, (121289/500000)⟩, ⟨239, true, (146029/1000000)⟩, ⟨237, true, (54519/500000)⟩, ⟨123, true, (51601/500000)⟩, ⟨169, true, (286729/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [75, 19, 16, 87, 18, 84, 51], ⟨36, true, (60297/500000)⟩⟩, ⟨.polynomial 11, [8, 88, 76, 86, 39, 85, 52], ⟨136, true, (22941/200000)⟩⟩, ⟨.polynomial 49, [21, 78, 86, 28, 99, 7, 25], ⟨26, true, (30497/250000)⟩⟩, ⟨.polynomial 13, [68, 21, 93, 41, 20, 78, 48], ⟨16, true, (160881/1000000)⟩⟩, ⟨.polynomial 15, [102, 75, 99, 17, 41, 25, 51], ⟨47, true, (100079/500000)⟩⟩, ⟨.polynomial 50, [18, 72, 79, 13, 17, 73, 52], ⟨479, true, (26189/250000)⟩⟩, ⟨.polynomial 17, [25, 74, 91, 100, 105, 27, 65], ⟨257, true, (55359/500000)⟩⟩, ⟨.polynomial 18, [103, 14, 8, 3, 46, 72, 61], ⟨146, true, (148141/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (148141/1000000)⟩, ⟨257, true, (55359/500000)⟩, ⟨479, true, (26189/250000)⟩, ⟨47, true, (100079/500000)⟩, ⟨16, true, (160881/1000000)⟩, ⟨26, true, (30497/250000)⟩, ⟨136, true, (22941/200000)⟩, ⟨36, true, (60297/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 51, [89, 73, 16, 41, 85, 77, 44], ⟨568, true, (68831/500000)⟩⟩, ⟨.polynomial 52, [79, 42, 47, 78, 21, 74, 45], ⟨689, true, (4189/31250)⟩⟩, ⟨.polynomial 53, [7, 107, 94], ⟨24, true, (76997/250000)⟩⟩, ⟨.polynomial 54, [10, 108, 90], ⟨34, true, (153297/500000)⟩⟩, ⟨.polynomial 21, [7, 101, 6], ⟨49, true, (198957/500000)⟩⟩, ⟨.polynomial 22, [9, 103, 78], ⟨18, true, (346881/1000000)⟩⟩, ⟨.polynomial 24, [7, 16, 82], ⟨125, true, (82503/250000)⟩⟩, ⟨.polynomial 55, [86, 9, 79], ⟨149, true, (72689/250000)⟩⟩]
def state11 : List Endpoint := [⟨149, true, (72689/250000)⟩, ⟨125, true, (82503/250000)⟩, ⟨18, true, (346881/1000000)⟩, ⟨49, true, (198957/500000)⟩, ⟨34, true, (153297/500000)⟩, ⟨24, true, (76997/250000)⟩, ⟨689, true, (4189/31250)⟩, ⟨568, true, (68831/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [32, 78], ⟨269, true, (149019/1000000)⟩⟩, ⟨.polynomial 30, [25], ⟨134, false, (169479/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 86, 110, 112, 7, 33, 103], ⟨247, true, (330073/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [76, 87, 111, 113, 115, 92, 39], ⟨478, true, (65009/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 86, 109, 114, 17, 103, 3], ⟨267, true, (52577/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 11, 37, 111, 122, 107, 25], ⟨236, true, (24659/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [74, 14, 53, 106, 71, 65], ⟨169, false, (24549/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [48, 52, 2, 107, 109, 101, 33], ⟨368, true, (60849/500000)⟩⟩]
def state12 : List Endpoint := [⟨368, true, (60849/500000)⟩, ⟨169, false, (24549/50000)⟩, ⟨236, true, (24659/250000)⟩, ⟨267, true, (52577/500000)⟩, ⟨478, true, (65009/500000)⟩, ⟨247, true, (330073/1000000)⟩, ⟨134, false, (169479/250000)⟩, ⟨269, true, (149019/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨368, true, (60849/500000)⟩, ⟨169, false, (24549/50000)⟩, ⟨236, true, (24659/250000)⟩, ⟨267, true, (52577/500000)⟩, ⟨478, true, (65009/500000)⟩, ⟨247, true, (330073/1000000)⟩, ⟨134, false, (169479/250000)⟩, ⟨149, true, (72689/250000)⟩, ⟨125, true, (82503/250000)⟩, ⟨18, true, (346881/1000000)⟩, ⟨49, true, (198957/500000)⟩, ⟨34, true, (153297/500000)⟩, ⟨24, true, (76997/250000)⟩, ⟨689, true, (4189/31250)⟩, ⟨568, true, (68831/500000)⟩, ⟨257, true, (55359/500000)⟩, ⟨479, true, (26189/250000)⟩, ⟨136, true, (22941/200000)⟩, ⟨589, true, (113449/1000000)⟩, ⟨489, true, (109321/1000000)⟩, ⟨127, true, (63147/500000)⟩, ⟨14, true, (121289/500000)⟩, ⟨123, true, (51601/500000)⟩, ⟨169, true, (286729/1000000)⟩, ⟨145, true, (80521/250000)⟩, ⟨349, true, (345759/1000000)⟩, ⟨347, true, (154629/500000)⟩, ⟨245, true, (64093/200000)⟩, ⟨69, true, (161091/500000)⟩, ⟨457, true, (34021/250000)⟩, ⟨678, true, (98593/1000000)⟩, ⟨347, false, (561667/1000000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨27, true, (136877/1000000)⟩, ⟨378, false, (575857/1000000)⟩, ⟨126, true, (147081/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨129, false, (8583062951/15625000000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (434462047101/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨58, false, (437456403507/500000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨49, false, (16754998221/20000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (132731/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨345, true, (66277/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17492690531/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 22, 24, 25, 26, 27, 30, 31, 32, 36, 37, 39, 40, 45, 46, 47, 49, 51, 54, 55, 59, 61, 62, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [46, 59, 74, 35, 27, 24, 65], ⟨456, true, (14389/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [47, 60, 75, 36, 6, 64, 5], ⟨467, true, (125951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [33, 0, 70, 73, 95, 14, 35], ⟨26, true, (67931/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [34, 1, 71, 74, 25, 80, 23], ⟨126, true, (164443/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [46, 63, 4, 21, 30, 67, 8], ⟨467, true, (128301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [47, 64, 5, 22, 30, 12, 24], ⟨469, true, (173189/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [40, 36, 6, 74, 43, 90, 15], ⟨16, true, (82923/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [47, 68, 70, 36, 19, 99, 98], ⟨27, true, (1133/8000)⟩⟩]
def state13 : List Endpoint := [⟨27, true, (1133/8000)⟩, ⟨16, true, (82923/500000)⟩, ⟨469, true, (173189/1000000)⟩, ⟨467, true, (128301/1000000)⟩, ⟨126, true, (164443/1000000)⟩, ⟨26, true, (67931/500000)⟩, ⟨467, true, (125951/1000000)⟩, ⟨456, true, (14389/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 69, 71, 37, 19, 98, 45], ⟨37, true, (40597/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [49, 70, 72, 38, 86, 17], ⟨127, true, (15967/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [50, 71, 73, 39, 54, 16], ⟨347, false, (266347/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [51, 72, 74, 40, 73, 25, 70], ⟨678, true, (50157/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 70, 28, 75, 101, 5, 40], ⟨67, true, (4551/31250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 70, 71, 49, 37, 12, 77], ⟨457, true, (146031/1000000)⟩⟩, ⟨.polynomial 56, [26, 63], ⟨25, true, (193091/1000000)⟩⟩, ⟨.polynomial 32, [12, 104, 91], ⟨24, true, (160931/500000)⟩⟩]
def state14 : List Endpoint := [⟨24, true, (160931/500000)⟩, ⟨25, true, (193091/1000000)⟩, ⟨457, true, (146031/1000000)⟩, ⟨67, true, (4551/31250)⟩, ⟨678, true, (50157/500000)⟩, ⟨347, false, (266347/500000)⟩, ⟨127, true, (15967/125000)⟩, ⟨37, true, (40597/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 0, [7, 97, 82], ⟨39, true, (63847/125000)⟩⟩, ⟨.polynomial 33, [10, 99, 76], ⟨18, true, (175923/500000)⟩⟩, ⟨.polynomial 34, [5, 99, 75], ⟨69, true, (20727/62500)⟩⟩, ⟨.polynomial 35, [95, 94, 18], ⟨245, true, (32989/100000)⟩⟩, ⟨.polynomial 36, [35, 10, 81], ⟨125, true, (165727/500000)⟩⟩, ⟨.polynomial 37, [92, 89, 16], ⟨347, true, (314301/1000000)⟩⟩, ⟨.polynomial 38, [93, 89, 16], ⟨349, true, (359189/1000000)⟩⟩, ⟨.polynomial 39, [40, 23, 82], ⟨138, true, (329403/1000000)⟩⟩]
def state15 : List Endpoint := [⟨138, true, (329403/1000000)⟩, ⟨349, true, (359189/1000000)⟩, ⟨347, true, (314301/1000000)⟩, ⟨125, true, (165727/500000)⟩, ⟨245, true, (32989/100000)⟩, ⟨69, true, (20727/62500)⟩, ⟨18, true, (175923/500000)⟩, ⟨39, true, (63847/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [92, 24, 12], ⟨378, true, (78753/250000)⟩⟩, ⟨.polynomial 41, [25, 92, 38], ⟨389, true, (174373/500000)⟩⟩, ⟨.polynomial 42, [12, 89, 87], ⟨145, true, (332031/1000000)⟩⟩, ⟨.polynomial 44, [120, 3, 64, 105, 83], ⟨123, true, (105421/1000000)⟩⟩, ⟨.polynomial 46, [121, 2, 11, 106, 84], ⟨239, true, (148933/1000000)⟩⟩, ⟨.polynomial 57, [50, 94, 117, 2, 84], ⟨148, true, (166951/1000000)⟩⟩, ⟨.polynomial 47, [67, 3, 117, 102, 73], ⟨14, true, (245777/1000000)⟩⟩, ⟨.polynomial 5, [108, 92, 10, 94, 71], ⟨127, true, (31993/250000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (31993/250000)⟩, ⟨14, true, (245777/1000000)⟩, ⟨148, true, (166951/1000000)⟩, ⟨239, true, (148933/1000000)⟩, ⟨123, true, (105421/1000000)⟩, ⟨145, true, (332031/1000000)⟩, ⟨389, true, (174373/500000)⟩, ⟨378, true, (78753/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨127, true, (31993/250000)⟩, ⟨14, true, (245777/1000000)⟩, ⟨148, true, (166951/1000000)⟩, ⟨239, true, (148933/1000000)⟩, ⟨123, true, (105421/1000000)⟩, ⟨145, true, (332031/1000000)⟩, ⟨378, true, (78753/250000)⟩, ⟨349, true, (359189/1000000)⟩, ⟨347, true, (314301/1000000)⟩, ⟨245, true, (32989/100000)⟩, ⟨69, true, (20727/62500)⟩, ⟨18, true, (175923/500000)⟩, ⟨39, true, (63847/125000)⟩, ⟨24, true, (160931/500000)⟩, ⟨25, true, (193091/1000000)⟩, ⟨457, true, (146031/1000000)⟩, ⟨347, false, (266347/500000)⟩, ⟨27, true, (1133/8000)⟩, ⟨16, true, (82923/500000)⟩, ⟨467, true, (128301/1000000)⟩, ⟨126, true, (164443/1000000)⟩, ⟨26, true, (67931/500000)⟩, ⟨368, true, (60849/500000)⟩, ⟨236, true, (24659/250000)⟩, ⟨267, true, (52577/500000)⟩, ⟨478, true, (65009/500000)⟩, ⟨134, false, (169479/250000)⟩, ⟨149, true, (72689/250000)⟩, ⟨49, true, (198957/500000)⟩, ⟨136, true, (22941/200000)⟩, ⟨589, true, (113449/1000000)⟩, ⟨169, true, (286729/1000000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨129, false, (8583062951/15625000000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (434462047101/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨58, false, (437456403507/500000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨49, false, (16754998221/20000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (132731/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨345, true, (66277/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 21, 24, 25, 27, 28, 29, 32, 34, 35, 36, 38, 39, 42, 49, 50, 55, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [84, 30, 76, 62, 48], ⟨489, true, (109947/1000000)⟩⟩, ⟨.polynomial 9, [82, 0, 77, 62, 51], ⟨589, true, (56829/500000)⟩⟩, ⟨.polynomial 48, [66, 15, 12, 77, 14, 74, 46], ⟨36, true, (123607/1000000)⟩⟩, ⟨.polynomial 58, [28, 26, 9, 75, 70, 27, 19], ⟨268, true, (97429/1000000)⟩⟩, ⟨.polynomial 15, [90, 64, 87, 12, 38, 19, 44], ⟨47, true, (204979/1000000)⟩⟩, ⟨.polynomial 50, [13, 62, 68, 10, 12, 63, 45], ⟨479, true, (107803/1000000)⟩⟩, ⟨.polynomial 17, [19, 64, 79, 88, 93, 21, 57], ⟨257, true, (28461/250000)⟩⟩, ⟨.polynomial 18, [91, 38, 6, 25, 35, 63, 54], ⟨146, true, (154573/1000000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (154573/1000000)⟩, ⟨257, true, (28461/250000)⟩, ⟨479, true, (107803/1000000)⟩, ⟨47, true, (204979/1000000)⟩, ⟨268, true, (97429/1000000)⟩, ⟨36, true, (123607/1000000)⟩, ⟨589, true, (56829/500000)⟩, ⟨489, true, (109947/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [78, 64, 13, 30, 74, 67, 34], ⟨568, true, (4707/31250)⟩⟩, ⟨.polynomial 52, [36, 31, 44, 68, 16, 65, 35], ⟨689, true, (9289/62500)⟩⟩, ⟨.polynomial 54, [7, 95, 78], ⟨34, true, (309607/1000000)⟩⟩, ⟨.polynomial 21, [6, 88, 5], ⟨49, true, (202891/500000)⟩⟩, ⟨.polynomial 24, [5, 12, 70], ⟨125, true, (10463/31250)⟩⟩, ⟨.polynomial 55, [73, 7, 68], ⟨149, true, (293803/1000000)⟩⟩, ⟨.polynomial 30, [19], ⟨134, false, (667969/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 73, 95, 97, 36, 86, 35], ⟨267, true, (109343/1000000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (109343/1000000)⟩, ⟨134, false, (667969/1000000)⟩, ⟨149, true, (293803/1000000)⟩, ⟨125, true, (10463/31250)⟩, ⟨49, true, (202891/500000)⟩, ⟨34, true, (309607/1000000)⟩, ⟨689, true, (9289/62500)⟩, ⟨568, true, (4707/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 74, 96, 98, 100, 78, 18], ⟨478, true, (16271/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [64, 7, 27, 95, 105, 91, 20], ⟨236, true, (19789/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [63, 10, 38, 90, 60, 54], ⟨169, false, (15343/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 38, 3, 91, 93, 86, 25], ⟨368, true, (122609/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [63, 76, 16, 40, 29, 25, 82], ⟨456, true, (73659/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [37, 40, 86, 89, 109, 34, 38], ⟨26, true, (35361/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [38, 41, 87, 90, 26, 95, 22], ⟨126, true, (169511/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [62, 79, 3, 52, 31, 83, 6], ⟨467, true, (64503/500000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (64503/500000)⟩, ⟨126, true, (169511/1000000)⟩, ⟨26, true, (35361/250000)⟩, ⟨456, true, (73659/500000)⟩, ⟨368, true, (122609/1000000)⟩, ⟨169, false, (15343/31250)⟩, ⟨236, true, (19789/200000)⟩, ⟨478, true, (16271/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [63, 80, 4, 53, 31, 10, 23], ⟨469, true, (17621/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [63, 15, 89, 5, 59, 36, 104], ⟨16, true, (167951/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [63, 84, 86, 41, 39, 40, 113], ⟨27, true, (146871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 85, 87, 42, 16, 113, 61], ⟨37, true, (325269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [65, 86, 88, 43, 101, 15], ⟨127, true, (64261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 87, 89, 44, 70, 14], ⟨347, false, (105201/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [67, 88, 90, 45, 89, 21, 86], ⟨678, true, (25609/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [67, 86, 25, 91, 116, 5, 41], ⟨67, true, (74023/500000)⟩⟩]
def state20 : List Endpoint := [⟨67, true, (74023/500000)⟩, ⟨678, true, (25609/250000)⟩, ⟨347, false, (105201/200000)⟩, ⟨127, true, (64261/500000)⟩, ⟨37, true, (325269/1000000)⟩, ⟨27, true, (146871/1000000)⟩, ⟨16, true, (167951/1000000)⟩, ⟨469, true, (17621/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨67, true, (74023/500000)⟩, ⟨678, true, (25609/250000)⟩, ⟨347, false, (105201/200000)⟩, ⟨127, true, (64261/500000)⟩, ⟨37, true, (325269/1000000)⟩, ⟨27, true, (146871/1000000)⟩, ⟨16, true, (167951/1000000)⟩, ⟨469, true, (17621/100000)⟩, ⟨467, true, (64503/500000)⟩, ⟨126, true, (169511/1000000)⟩, ⟨26, true, (35361/250000)⟩, ⟨456, true, (73659/500000)⟩, ⟨368, true, (122609/1000000)⟩, ⟨169, false, (15343/31250)⟩, ⟨236, true, (19789/200000)⟩, ⟨478, true, (16271/125000)⟩, ⟨267, true, (109343/1000000)⟩, ⟨134, false, (667969/1000000)⟩, ⟨149, true, (293803/1000000)⟩, ⟨49, true, (202891/500000)⟩, ⟨689, true, (9289/62500)⟩, ⟨257, true, (28461/250000)⟩, ⟨589, true, (56829/500000)⟩, ⟨14, true, (245777/1000000)⟩, ⟨145, true, (332031/1000000)⟩, ⟨24, true, (160931/500000)⟩, ⟨136, true, (22941/200000)⟩, ⟨169, true, (286729/1000000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨129, false, (8583062951/15625000000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (434462047101/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨58, false, (437456403507/500000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨49, false, (16754998221/20000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 25, 30, 33, 37, 45, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 50, 51, 29, 24, 11, 57], ⟨457, true, (29713/200000)⟩⟩, ⟨.polynomial 56, [26, 43], ⟨25, true, (20179/100000)⟩⟩, ⟨.polynomial 32, [12, 81, 68], ⟨24, true, (81861/250000)⟩⟩, ⟨.polynomial 0, [7, 74, 62], ⟨39, true, (511269/1000000)⟩⟩, ⟨.polynomial 33, [10, 76, 56], ⟨18, true, (353951/1000000)⟩⟩, ⟨.polynomial 34, [5, 76, 55], ⟨69, true, (167023/500000)⟩⟩, ⟨.polynomial 35, [72, 71, 17], ⟨245, true, (166659/500000)⟩⟩, ⟨.polynomial 36, [28, 10, 61], ⟨125, true, (167683/500000)⟩⟩]
def state21 : List Endpoint := [⟨125, true, (167683/500000)⟩, ⟨245, true, (166659/500000)⟩, ⟨69, true, (167023/500000)⟩, ⟨18, true, (353951/1000000)⟩, ⟨39, true, (511269/1000000)⟩, ⟨24, true, (81861/250000)⟩, ⟨25, true, (20179/100000)⟩, ⟨457, true, (29713/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [71, 69, 16], ⟨347, true, (157503/500000)⟩⟩, ⟨.polynomial 38, [72, 69, 16], ⟨349, true, (36221/100000)⟩⟩, ⟨.polynomial 39, [36, 22, 62], ⟨138, true, (165157/500000)⟩⟩, ⟨.polynomial 40, [72, 23, 12], ⟨378, true, (63609/200000)⟩⟩, ⟨.polynomial 41, [24, 72, 32], ⟨389, true, (364233/1000000)⟩⟩, ⟨.polynomial 42, [12, 69, 67], ⟨145, true, (66913/200000)⟩⟩, ⟨.polynomial 44, [96, 3, 44, 82, 63], ⟨123, true, (52789/500000)⟩⟩, ⟨.polynomial 46, [97, 2, 11, 83, 64], ⟨239, true, (75851/500000)⟩⟩]
def state22 : List Endpoint := [⟨239, true, (75851/500000)⟩, ⟨123, true, (52789/500000)⟩, ⟨145, true, (66913/200000)⟩, ⟨389, true, (364233/1000000)⟩, ⟨378, true, (63609/200000)⟩, ⟨138, true, (165157/500000)⟩, ⟨349, true, (36221/100000)⟩, ⟨347, true, (157503/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 57, [39, 74, 94, 2, 64], ⟨148, true, (168407/1000000)⟩⟩, ⟨.polynomial 47, [47, 3, 94, 81, 53], ⟨14, true, (3853/15625)⟩⟩, ⟨.polynomial 5, [85, 72, 10, 74, 51], ⟨127, true, (32153/250000)⟩⟩, ⟨.polynomial 7, [97, 41, 89, 77, 63], ⟨489, true, (110013/1000000)⟩⟩, ⟨.polynomial 9, [95, 0, 90, 77, 66], ⟨589, true, (1421/12500)⟩⟩, ⟨.polynomial 48, [81, 18, 15, 90, 17, 87, 61], ⟨36, true, (31127/250000)⟩⟩, ⟨.polynomial 58, [37, 36, 10, 88, 84, 38, 24], ⟨268, true, (100049/1000000)⟩⟩, ⟨.polynomial 50, [14, 76, 82, 9, 13, 77, 59], ⟨479, true, (54237/500000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (54237/500000)⟩, ⟨268, true, (100049/1000000)⟩, ⟨36, true, (31127/250000)⟩, ⟨589, true, (1421/12500)⟩, ⟨489, true, (110013/1000000)⟩, ⟨127, true, (32153/250000)⟩, ⟨14, true, (3853/15625)⟩, ⟨148, true, (168407/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 17, [21, 78, 91, 100, 105, 23, 71], ⟨257, true, (2297/20000)⟩⟩, ⟨.polynomial 18, [103, 52, 5, 31, 44, 77, 68], ⟨146, true, (77843/500000)⟩⟩, ⟨.polynomial 52, [44, 38, 57, 81, 16, 78, 43], ⟨689, true, (152213/1000000)⟩⟩, ⟨.polynomial 54, [5, 106, 90], ⟨34, true, (77627/250000)⟩⟩, ⟨.polynomial 24, [3, 9, 82], ⟨125, true, (168231/500000)⟩⟩, ⟨.polynomial 55, [85, 5, 80], ⟨149, true, (147237/500000)⟩⟩, ⟨.polynomial 30, [16], ⟨134, false, (133087/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 85, 105, 107, 41, 96, 40], ⟨267, true, (55433/500000)⟩⟩]
def state24 : List Endpoint := [⟨267, true, (55433/500000)⟩, ⟨134, false, (133087/200000)⟩, ⟨149, true, (147237/500000)⟩, ⟨125, true, (168231/500000)⟩, ⟨34, true, (77627/250000)⟩, ⟨689, true, (152213/1000000)⟩, ⟨146, true, (77843/500000)⟩, ⟨257, true, (2297/20000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [77, 86, 106, 108, 110, 90, 15], ⟨478, true, (130377/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 6, 27, 105, 115, 101, 17], ⟨236, true, (99239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [75, 8, 43, 100, 72, 66], ⟨169, false, (19639/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 43, 3, 101, 103, 97, 23], ⟨368, true, (123013/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [75, 88, 13, 45, 29, 22, 94], ⟨456, true, (74377/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [39, 45, 98, 100, 119, 34, 42], ⟨26, true, (5759/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [40, 46, 99, 101, 23, 105, 19], ⟨126, true, (8527/50000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [74, 91, 3, 65, 30, 95, 6], ⟨467, true, (8071/62500)⟩⟩]
def state25 : List Endpoint := [⟨467, true, (8071/62500)⟩, ⟨126, true, (8527/50000)⟩, ⟨26, true, (5759/40000)⟩, ⟨456, true, (74377/500000)⟩, ⟨368, true, (123013/1000000)⟩, ⟨169, false, (19639/40000)⟩, ⟨236, true, (99239/1000000)⟩, ⟨478, true, (130377/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨467, true, (8071/62500)⟩, ⟨126, true, (8527/50000)⟩, ⟨26, true, (5759/40000)⟩, ⟨456, true, (74377/500000)⟩, ⟨368, true, (123013/1000000)⟩, ⟨169, false, (19639/40000)⟩, ⟨236, true, (99239/1000000)⟩, ⟨478, true, (130377/1000000)⟩, ⟨267, true, (55433/500000)⟩, ⟨134, false, (133087/200000)⟩, ⟨149, true, (147237/500000)⟩, ⟨125, true, (168231/500000)⟩, ⟨34, true, (77627/250000)⟩, ⟨689, true, (152213/1000000)⟩, ⟨257, true, (2297/20000)⟩, ⟨479, true, (54237/500000)⟩, ⟨589, true, (1421/12500)⟩, ⟨489, true, (110013/1000000)⟩, ⟨14, true, (3853/15625)⟩, ⟨145, true, (66913/200000)⟩, ⟨349, true, (36221/100000)⟩, ⟨69, true, (167023/500000)⟩, ⟨18, true, (353951/1000000)⟩, ⟨24, true, (81861/250000)⟩, ⟨25, true, (20179/100000)⟩, ⟨457, true, (29713/200000)⟩, ⟨136, true, (22941/200000)⟩, ⟨169, true, (286729/1000000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨129, false, (8583062951/15625000000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (434462047101/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨58, false, (437456403507/500000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨49, false, (16754998221/20000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 26, 30, 34, 35, 37, 38, 39, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [35, 52, 4, 26, 20, 10, 17], ⟨469, true, (17689/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [35, 14, 61, 5, 31, 23, 74], ⟨16, true, (84601/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [35, 56, 58, 27, 25, 26, 83], ⟨27, true, (14921/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 57, 59, 28, 15, 83, 33], ⟨37, true, (325417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [37, 58, 60, 29, 71, 15], ⟨127, true, (16099/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [38, 59, 61, 30, 42, 14], ⟨347, false, (524301/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [38, 57, 21, 62, 85, 4, 27], ⟨67, true, (18599/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 58, 22, 63, 62, 59, 20], ⟨678, true, (103013/1000000)⟩⟩]
def state26 : List Endpoint := [⟨678, true, (103013/1000000)⟩, ⟨67, true, (18599/125000)⟩, ⟨347, false, (524301/1000000)⟩, ⟨127, true, (16099/125000)⟩, ⟨37, true, (325417/1000000)⟩, ⟨27, true, (14921/100000)⟩, ⟨16, true, (84601/500000)⟩, ⟨469, true, (17689/100000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 58, 59, 37, 27, 11, 65], ⟨457, true, (149317/1000000)⟩⟩, ⟨.polynomial 56, [32, 51], ⟨25, true, (205289/1000000)⟩⟩, ⟨.polynomial 32, [12, 89, 76], ⟨24, true, (13199/40000)⟩⟩, ⟨.polynomial 0, [7, 82, 70], ⟨39, true, (511417/1000000)⟩⟩, ⟨.polynomial 33, [10, 84, 64], ⟨18, true, (177601/500000)⟩⟩, ⟨.polynomial 34, [6, 84, 63], ⟨69, true, (41849/125000)⟩⟩, ⟨.polynomial 35, [80, 79, 17], ⟨245, true, (167377/500000)⟩⟩, ⟨.polynomial 36, [29, 10, 69], ⟨125, true, (168321/500000)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (168321/500000)⟩, ⟨245, true, (167377/500000)⟩, ⟨69, true, (41849/125000)⟩, ⟨18, true, (177601/500000)⟩, ⟨39, true, (511417/1000000)⟩, ⟨24, true, (13199/40000)⟩, ⟨25, true, (205289/1000000)⟩, ⟨457, true, (149317/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [79, 77, 16], ⟨347, true, (4924/15625)⟩⟩, ⟨.polynomial 38, [80, 77, 16], ⟨349, true, (36289/100000)⟩⟩, ⟨.polynomial 39, [44, 22, 70], ⟨138, true, (165359/500000)⟩⟩, ⟨.polynomial 40, [80, 23, 11], ⟨378, true, (159513/500000)⟩⟩, ⟨.polynomial 41, [24, 80, 33], ⟨389, true, (184113/500000)⟩⟩, ⟨.polynomial 42, [12, 77, 75], ⟨145, true, (335317/1000000)⟩⟩, ⟨.polynomial 44, [104, 3, 52, 90, 71], ⟨123, true, (6603/62500)⟩⟩, ⟨.polynomial 46, [105, 2, 11, 91, 72], ⟨239, true, (7621/50000)⟩⟩]
def state28 : List Endpoint := [⟨239, true, (7621/50000)⟩, ⟨123, true, (6603/62500)⟩, ⟨145, true, (335317/1000000)⟩, ⟨389, true, (184113/500000)⟩, ⟨378, true, (159513/500000)⟩, ⟨138, true, (165359/500000)⟩, ⟨349, true, (36289/100000)⟩, ⟨347, true, (4924/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [42, 82, 102, 2, 72], ⟨148, true, (168821/1000000)⟩⟩, ⟨.polynomial 47, [55, 3, 102, 89, 61], ⟨14, true, (123417/500000)⟩⟩, ⟨.polynomial 5, [93, 80, 10, 82, 59], ⟨127, true, (128821/1000000)⟩⟩, ⟨.polynomial 7, [105, 43, 97, 85, 71], ⟨489, true, (5501/50000)⟩⟩, ⟨.polynomial 9, [103, 0, 98, 85, 74], ⟨589, true, (56841/500000)⟩⟩, ⟨.polynomial 48, [89, 18, 15, 98, 17, 95, 69], ⟨36, true, (15609/125000)⟩⟩, ⟨.polynomial 58, [37, 36, 10, 96, 92, 38, 24], ⟨268, true, (100931/1000000)⟩⟩, ⟨.polynomial 15, [111, 87, 108, 14, 61, 22, 67], ⟨47, true, (6447/31250)⟩⟩]
def state29 : List Endpoint := [⟨47, true, (6447/31250)⟩, ⟨268, true, (100931/1000000)⟩, ⟨36, true, (15609/125000)⟩, ⟨589, true, (56841/500000)⟩, ⟨489, true, (5501/50000)⟩, ⟨127, true, (128821/1000000)⟩, ⟨14, true, (123417/500000)⟩, ⟨148, true, (168821/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [15, 85, 91, 10, 14, 86, 68], ⟨479, true, (108641/1000000)⟩⟩, ⟨.polynomial 17, [22, 87, 100, 109, 114, 24, 80], ⟨257, true, (115257/1000000)⟩⟩, ⟨.polynomial 52, [44, 38, 65, 89, 16, 86, 43], ⟨689, true, (15319/100000)⟩⟩, ⟨.polynomial 54, [5, 114, 98], ⟨34, true, (38859/125000)⟩⟩, ⟨.polynomial 21, [4, 107, 3], ⟨49, true, (81589/200000)⟩⟩, ⟨.polynomial 24, [3, 10, 91], ⟨125, true, (168539/500000)⟩⟩, ⟨.polynomial 55, [94, 5, 89], ⟨149, true, (294641/1000000)⟩⟩, ⟨.polynomial 30, [17], ⟨134, false, (664683/1000000)⟩⟩]
def state30 : List Endpoint := [⟨134, false, (664683/1000000)⟩, ⟨149, true, (294641/1000000)⟩, ⟨125, true, (168539/500000)⟩, ⟨49, true, (81589/200000)⟩, ⟨34, true, (38859/125000)⟩, ⟨689, true, (15319/100000)⟩, ⟨257, true, (115257/1000000)⟩, ⟨479, true, (108641/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨134, false, (664683/1000000)⟩, ⟨149, true, (294641/1000000)⟩, ⟨125, true, (168539/500000)⟩, ⟨49, true, (81589/200000)⟩, ⟨34, true, (38859/125000)⟩, ⟨689, true, (15319/100000)⟩, ⟨257, true, (115257/1000000)⟩, ⟨479, true, (108641/1000000)⟩, ⟨268, true, (100931/1000000)⟩, ⟨589, true, (56841/500000)⟩, ⟨489, true, (5501/50000)⟩, ⟨127, true, (128821/1000000)⟩, ⟨14, true, (123417/500000)⟩, ⟨148, true, (168821/1000000)⟩, ⟨239, true, (7621/50000)⟩, ⟨123, true, (6603/62500)⟩, ⟨145, true, (335317/1000000)⟩, ⟨378, true, (159513/500000)⟩, ⟨349, true, (36289/100000)⟩, ⟨347, true, (4924/15625)⟩, ⟨245, true, (167377/500000)⟩, ⟨69, true, (41849/125000)⟩, ⟨18, true, (177601/500000)⟩, ⟨24, true, (13199/40000)⟩, ⟨25, true, (205289/1000000)⟩, ⟨457, true, (149317/1000000)⟩, ⟨347, false, (524301/1000000)⟩, ⟨27, true, (14921/100000)⟩, ⟨467, true, (8071/62500)⟩, ⟨126, true, (8527/50000)⟩, ⟨26, true, (5759/40000)⟩, ⟨169, false, (19639/40000)⟩, ⟨136, true, (22941/200000)⟩, ⟨169, true, (286729/1000000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨129, false, (8583062951/15625000000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (434462047101/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨58, false, (437456403507/500000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 27, 29, 30, 31, 34, 37, 40, 41, 42, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 59, 79, 81, 30, 70, 29], ⟨267, true, (891/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [52, 60, 80, 82, 84, 64, 14], ⟨478, true, (32609/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [51, 7, 23, 79, 89, 75, 16], ⟨236, true, (24829/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [37, 31, 2, 74, 76, 70, 20], ⟨368, true, (15393/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [49, 61, 12, 33, 24, 20, 67], ⟨456, true, (149261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [31, 33, 71, 73, 92, 28, 32], ⟨26, true, (36251/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [32, 34, 72, 74, 21, 78, 17], ⟨126, true, (85417/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [48, 64, 3, 39, 26, 68, 5], ⟨467, true, (129163/1000000)⟩⟩]
def state31 : List Endpoint := [⟨467, true, (129163/1000000)⟩, ⟨126, true, (85417/500000)⟩, ⟨26, true, (36251/250000)⟩, ⟨456, true, (149261/1000000)⟩, ⟨368, true, (15393/125000)⟩, ⟨236, true, (24829/250000)⟩, ⟨478, true, (32609/250000)⟩, ⟨267, true, (891/8000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [49, 65, 4, 40, 26, 9, 18], ⟨469, true, (177051/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [49, 14, 74, 5, 45, 31, 87], ⟨16, true, (84817/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 69, 71, 35, 33, 34, 96], ⟨27, true, (75099/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 70, 72, 36, 15, 96, 47], ⟨37, true, (81369/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [51, 71, 73, 37, 84, 14], ⟨127, true, (128893/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [52, 72, 74, 38, 56, 13], ⟨347, false, (130949/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [52, 70, 21, 75, 98, 4, 35], ⟨67, true, (149027/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 71, 22, 76, 75, 72, 20], ⟨678, true, (51589/500000)⟩⟩]
def state32 : List Endpoint := [⟨678, true, (51589/500000)⟩, ⟨67, true, (149027/1000000)⟩, ⟨347, false, (130949/250000)⟩, ⟨127, true, (128893/1000000)⟩, ⟨37, true, (81369/250000)⟩, ⟨27, true, (75099/500000)⟩, ⟨16, true, (84817/500000)⟩, ⟨469, true, (177051/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [47, 71, 72, 51, 32, 11, 78], ⟨457, true, (37389/250000)⟩⟩, ⟨.polynomial 56, [40, 65], ⟨25, true, (51719/250000)⟩⟩, ⟨.polynomial 32, [12, 102, 89], ⟨24, true, (82751/250000)⟩⟩, ⟨.polynomial 0, [7, 95, 83], ⟨39, true, (127869/250000)⟩⟩, ⟨.polynomial 33, [10, 97, 77], ⟨18, true, (177817/500000)⟩⟩, ⟨.polynomial 34, [6, 97, 76], ⟨69, true, (335027/1000000)⟩⟩, ⟨.polynomial 35, [93, 92, 17], ⟨245, true, (335261/1000000)⟩⟩, ⟨.polynomial 36, [29, 10, 82], ⟨125, true, (6743/20000)⟩⟩]
def state33 : List Endpoint := [⟨125, true, (6743/20000)⟩, ⟨245, true, (335261/1000000)⟩, ⟨69, true, (335027/1000000)⟩, ⟨18, true, (177817/500000)⟩, ⟨39, true, (127869/250000)⟩, ⟨24, true, (82751/250000)⟩, ⟨25, true, (51719/250000)⟩, ⟨457, true, (37389/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [92, 90, 16], ⟨347, true, (315163/1000000)⟩⟩, ⟨.polynomial 38, [93, 90, 16], ⟨349, true, (363051/1000000)⟩⟩, ⟨.polynomial 39, [58, 22, 83], ⟨138, true, (330849/1000000)⟩⟩, ⟨.polynomial 40, [93, 23, 11], ⟨378, true, (159661/500000)⟩⟩, ⟨.polynomial 41, [24, 93, 33], ⟨389, true, (184667/500000)⟩⟩, ⟨.polynomial 42, [12, 90, 88], ⟨145, true, (83889/250000)⟩⟩, ⟨.polynomial 44, [117, 3, 66, 103, 84], ⟨123, true, (105671/1000000)⟩⟩, ⟨.polynomial 46, [118, 2, 11, 104, 85], ⟨239, true, (76311/500000)⟩⟩]
def state34 : List Endpoint := [⟨239, true, (76311/500000)⟩, ⟨123, true, (105671/1000000)⟩, ⟨145, true, (83889/250000)⟩, ⟨389, true, (184667/500000)⟩, ⟨378, true, (159661/500000)⟩, ⟨138, true, (330849/1000000)⟩, ⟨349, true, (363051/1000000)⟩, ⟨347, true, (315163/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨239, true, (76311/500000)⟩, ⟨123, true, (105671/1000000)⟩, ⟨145, true, (83889/250000)⟩, ⟨378, true, (159661/500000)⟩, ⟨349, true, (363051/1000000)⟩, ⟨347, true, (315163/1000000)⟩, ⟨125, true, (6743/20000)⟩, ⟨245, true, (335261/1000000)⟩, ⟨69, true, (335027/1000000)⟩, ⟨18, true, (177817/500000)⟩, ⟨39, true, (127869/250000)⟩, ⟨24, true, (82751/250000)⟩, ⟨25, true, (51719/250000)⟩, ⟨457, true, (37389/250000)⟩, ⟨347, false, (130949/250000)⟩, ⟨27, true, (75099/500000)⟩, ⟨16, true, (84817/500000)⟩, ⟨467, true, (129163/1000000)⟩, ⟨126, true, (85417/500000)⟩, ⟨26, true, (36251/250000)⟩, ⟨368, true, (15393/125000)⟩, ⟨236, true, (24829/250000)⟩, ⟨478, true, (32609/250000)⟩, ⟨267, true, (891/8000)⟩, ⟨134, false, (664683/1000000)⟩, ⟨149, true, (294641/1000000)⟩, ⟨49, true, (81589/200000)⟩, ⟨589, true, (56841/500000)⟩, ⟨14, true, (123417/500000)⟩, ⟨136, true, (22941/200000)⟩, ⟨169, true, (286729/1000000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨129, false, (8583062951/15625000000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨124, false, (434462047101/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨58, false, (437456403507/500000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 41, 44, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [28, 60, 80, 2, 50], ⟨148, true, (3379/20000)⟩⟩, ⟨.polynomial 47, [34, 3, 80, 67, 40], ⟨14, true, (246911/1000000)⟩⟩, ⟨.polynomial 5, [71, 58, 8, 60, 38], ⟨127, true, (25781/200000)⟩⟩, ⟨.polynomial 7, [83, 30, 75, 63, 50], ⟨489, true, (110021/1000000)⟩⟩, ⟨.polynomial 48, [66, 15, 12, 75, 14, 72, 47], ⟨36, true, (125013/1000000)⟩⟩, ⟨.polynomial 58, [27, 26, 8, 73, 69, 28, 19], ⟨268, true, (101201/1000000)⟩⟩, ⟨.polynomial 50, [11, 61, 67, 8, 10, 62, 45], ⟨479, true, (108687/1000000)⟩⟩, ⟨.polynomial 17, [18, 63, 76, 85, 90, 20, 56], ⟨257, true, (23083/200000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (23083/200000)⟩, ⟨479, true, (108687/1000000)⟩, ⟨268, true, (101201/1000000)⟩, ⟨36, true, (125013/1000000)⟩, ⟨489, true, (110021/1000000)⟩, ⟨127, true, (25781/200000)⟩, ⟨14, true, (246911/1000000)⟩, ⟨148, true, (3379/20000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 18, [88, 38, 4, 24, 34, 62, 54], ⟨146, true, (156129/1000000)⟩⟩, ⟨.polynomial 52, [34, 29, 43, 66, 13, 63, 33], ⟨689, true, (6139/40000)⟩⟩, ⟨.polynomial 54, [5, 91, 75], ⟨34, true, (311013/1000000)⟩⟩, ⟨.polynomial 24, [3, 8, 67], ⟨125, true, (8433/25000)⟩⟩, ⟨.polynomial 55, [70, 5, 65], ⟨149, true, (294687/1000000)⟩⟩, ⟨.polynomial 30, [15], ⟨134, false, (166111/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [62, 70, 90, 92, 33, 81, 32], ⟨267, true, (27891/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 71, 91, 93, 95, 75, 14], ⟨478, true, (65227/500000)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (65227/500000)⟩, ⟨267, true, (27891/250000)⟩, ⟨134, false, (166111/250000)⟩, ⟨149, true, (294687/1000000)⟩, ⟨125, true, (8433/25000)⟩, ⟨34, true, (311013/1000000)⟩, ⟨689, true, (6139/40000)⟩, ⟨146, true, (156129/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 6, 24, 90, 100, 86, 16], ⟨236, true, (99337/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [61, 8, 35, 85, 58, 52], ⟨169, false, (245487/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [49, 35, 3, 86, 88, 82, 21], ⟨368, true, (7699/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [61, 73, 13, 37, 26, 21, 79], ⟨456, true, (5977/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [34, 37, 83, 85, 104, 31, 35], ⟨26, true, (145413/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [35, 38, 84, 86, 22, 90, 18], ⟨126, true, (85463/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [60, 76, 3, 51, 27, 80, 6], ⟨467, true, (12917/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [61, 77, 4, 52, 27, 10, 19], ⟨469, true, (177093/1000000)⟩⟩]
def state37 : List Endpoint := [⟨469, true, (177093/1000000)⟩, ⟨467, true, (12917/100000)⟩, ⟨126, true, (85463/500000)⟩, ⟨26, true, (145413/1000000)⟩, ⟨456, true, (5977/40000)⟩, ⟨368, true, (7699/62500)⟩, ⟨169, false, (245487/500000)⟩, ⟨236, true, (99337/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨469, true, (177093/1000000)⟩, ⟨467, true, (12917/100000)⟩, ⟨126, true, (85463/500000)⟩, ⟨26, true, (145413/1000000)⟩, ⟨456, true, (5977/40000)⟩, ⟨368, true, (7699/62500)⟩, ⟨169, false, (245487/500000)⟩, ⟨236, true, (99337/1000000)⟩, ⟨478, true, (65227/500000)⟩, ⟨267, true, (27891/250000)⟩, ⟨134, false, (166111/250000)⟩, ⟨149, true, (294687/1000000)⟩, ⟨125, true, (8433/25000)⟩, ⟨34, true, (311013/1000000)⟩, ⟨689, true, (6139/40000)⟩, ⟨257, true, (23083/200000)⟩, ⟨479, true, (108687/1000000)⟩, ⟨489, true, (110021/1000000)⟩, ⟨14, true, (246911/1000000)⟩, ⟨145, true, (83889/250000)⟩, ⟨69, true, (335027/1000000)⟩, ⟨18, true, (177817/500000)⟩, ⟨24, true, (82751/250000)⟩, ⟨25, true, (51719/250000)⟩, ⟨457, true, (37389/250000)⟩, ⟨136, true, (22941/200000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨249, false, (437987/500000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨14, false, (74981/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (108030745301/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 26, 32, 33, 35, 36, 37, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [32, 14, 54, 5, 28, 21, 67], ⟨16, true, (16977/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [32, 49, 51, 25, 23, 24, 76], ⟨27, true, (75313/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 50, 52, 26, 15, 76, 30], ⟨37, true, (325499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [34, 51, 53, 27, 64, 15], ⟨127, true, (32233/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [35, 52, 54, 28, 39, 14], ⟨347, false, (104727/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [35, 50, 21, 55, 78, 4, 25], ⟨67, true, (1491/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [36, 51, 22, 56, 55, 52, 20], ⟨678, true, (51613/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 51, 52, 34, 26, 11, 58], ⟨457, true, (2338/15625)⟩⟩]
def state38 : List Endpoint := [⟨457, true, (2338/15625)⟩, ⟨678, true, (51613/500000)⟩, ⟨67, true, (1491/10000)⟩, ⟨347, false, (104727/200000)⟩, ⟨127, true, (32233/250000)⟩, ⟨37, true, (325499/1000000)⟩, ⟨27, true, (75313/500000)⟩, ⟨16, true, (16977/100000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 56, [30, 46], ⟨25, true, (207521/1000000)⟩⟩, ⟨.polynomial 32, [12, 82, 69], ⟨24, true, (331413/1000000)⟩⟩, ⟨.polynomial 0, [7, 75, 63], ⟨39, true, (511499/1000000)⟩⟩, ⟨.polynomial 33, [10, 77, 57], ⟨18, true, (35577/100000)⟩⟩, ⟨.polynomial 34, [6, 77, 56], ⟨69, true, (3351/10000)⟩⟩, ⟨.polynomial 35, [73, 72, 17], ⟨245, true, (13417/40000)⟩⟩, ⟨.polynomial 36, [29, 10, 62], ⟨125, true, (337347/1000000)⟩⟩, ⟨.polynomial 37, [72, 70, 16], ⟨347, true, (31517/100000)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (31517/100000)⟩, ⟨125, true, (337347/1000000)⟩, ⟨245, true, (13417/40000)⟩, ⟨69, true, (3351/10000)⟩, ⟨18, true, (35577/100000)⟩, ⟨39, true, (511499/1000000)⟩, ⟨24, true, (331413/1000000)⟩, ⟨25, true, (207521/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [73, 70, 16], ⟨349, true, (363093/1000000)⟩⟩, ⟨.polynomial 39, [42, 22, 63], ⟨138, true, (330889/1000000)⟩⟩, ⟨.polynomial 40, [73, 23, 11], ⟨378, true, (31941/100000)⟩⟩, ⟨.polynomial 41, [24, 73, 33], ⟨389, true, (369659/1000000)⟩⟩, ⟨.polynomial 42, [12, 70, 68], ⟨145, true, (20977/62500)⟩⟩, ⟨.polynomial 44, [97, 3, 49, 83, 64], ⟨123, true, (52839/500000)⟩⟩, ⟨.polynomial 46, [98, 2, 11, 84, 65], ⟨239, true, (76341/500000)⟩⟩, ⟨.polynomial 57, [41, 75, 95, 2, 65], ⟨148, true, (168991/1000000)⟩⟩]
def state40 : List Endpoint := [⟨148, true, (168991/1000000)⟩, ⟨239, true, (76341/500000)⟩, ⟨123, true, (52839/500000)⟩, ⟨145, true, (20977/62500)⟩, ⟨389, true, (369659/1000000)⟩, ⟨378, true, (31941/100000)⟩, ⟨138, true, (330889/1000000)⟩, ⟨349, true, (363093/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [52, 3, 95, 82, 58], ⟨14, true, (49387/200000)⟩⟩, ⟨.polynomial 5, [86, 73, 10, 75, 56], ⟨127, true, (128937/1000000)⟩⟩, ⟨.polynomial 48, [80, 16, 13, 89, 15, 86, 63], ⟨36, true, (62533/500000)⟩⟩, ⟨.polynomial 58, [35, 34, 8, 87, 83, 36, 22], ⟨268, true, (10129/100000)⟩⟩, ⟨.polynomial 50, [12, 75, 81, 7, 11, 76, 62], ⟨479, true, (1087/10000)⟩⟩, ⟨.polynomial 17, [19, 77, 90, 99, 104, 21, 70], ⟨257, true, (4619/40000)⟩⟩, ⟨.polynomial 52, [41, 35, 59, 79, 13, 76, 40], ⟨689, true, (76781/500000)⟩⟩, ⟨.polynomial 54, [4, 104, 88], ⟨34, true, (155533/500000)⟩⟩]
def state41 : List Endpoint := [⟨34, true, (155533/500000)⟩, ⟨689, true, (76781/500000)⟩, ⟨257, true, (4619/40000)⟩, ⟨479, true, (1087/10000)⟩, ⟨268, true, (10129/100000)⟩, ⟨36, true, (62533/500000)⟩, ⟨127, true, (128937/1000000)⟩, ⟨14, true, (49387/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨34, true, (155533/500000)⟩, ⟨689, true, (76781/500000)⟩, ⟨257, true, (4619/40000)⟩, ⟨479, true, (1087/10000)⟩, ⟨268, true, (10129/100000)⟩, ⟨127, true, (128937/1000000)⟩, ⟨14, true, (49387/200000)⟩, ⟨148, true, (168991/1000000)⟩, ⟨239, true, (76341/500000)⟩, ⟨123, true, (52839/500000)⟩, ⟨145, true, (20977/62500)⟩, ⟨378, true, (31941/100000)⟩, ⟨349, true, (363093/1000000)⟩, ⟨245, true, (13417/40000)⟩, ⟨69, true, (3351/10000)⟩, ⟨18, true, (35577/100000)⟩, ⟨24, true, (331413/1000000)⟩, ⟨25, true, (207521/1000000)⟩, ⟨457, true, (2338/15625)⟩, ⟨347, false, (104727/200000)⟩, ⟨27, true, (75313/500000)⟩, ⟨467, true, (12917/100000)⟩, ⟨126, true, (85463/500000)⟩, ⟨26, true, (145413/1000000)⟩, ⟨169, false, (245487/500000)⟩, ⟨489, true, (110021/1000000)⟩, ⟨136, true, (22941/200000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (132731/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 22, 23, 24, 27, 30, 33, 34, 35, 38, 49, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 24, [2, 5, 46], ⟨125, true, (84353/250000)⟩⟩, ⟨.polynomial 55, [49, 4, 44], ⟨149, true, (2947/10000)⟩⟩, ⟨.polynomial 30, [12], ⟨134, false, (41523/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [42, 49, 67, 69, 19, 16, 61], ⟨247, true, (174469/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [43, 50, 68, 70, 27, 60, 26], ⟨267, true, (27909/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [44, 51, 69, 71, 72, 55, 12], ⟨478, true, (6523/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [44, 7, 20, 68, 77, 65, 14], ⟨236, true, (99343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [34, 28, 2, 64, 66, 61, 18], ⟨368, true, (24639/200000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (24639/200000)⟩, ⟨236, true, (99343/1000000)⟩, ⟨478, true, (6523/50000)⟩, ⟨267, true, (27909/250000)⟩, ⟨247, true, (174469/500000)⟩, ⟨134, false, (41523/62500)⟩, ⟨149, true, (2947/10000)⟩, ⟨125, true, (84353/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [45, 52, 12, 30, 21, 18, 58], ⟨456, true, (74739/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [46, 53, 13, 31, 5, 57, 3], ⟨467, true, (64601/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [29, 0, 63, 65, 81, 26, 30], ⟨26, true, (145577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [30, 1, 64, 66, 20, 69, 16], ⟨126, true, (42739/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [46, 56, 4, 38, 24, 10, 37], ⟨469, true, (177103/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [46, 14, 65, 5, 42, 28, 76], ⟨16, true, (169811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [46, 60, 62, 32, 30, 31, 84], ⟨27, true, (150799/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 61, 63, 33, 15, 84, 44], ⟨37, true, (81377/250000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (81377/250000)⟩, ⟨27, true, (150799/1000000)⟩, ⟨16, true, (169811/1000000)⟩, ⟨469, true, (177103/1000000)⟩, ⟨126, true, (42739/250000)⟩, ⟨26, true, (145577/1000000)⟩, ⟨467, true, (64601/500000)⟩, ⟨456, true, (74739/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [48, 62, 64, 34, 74, 15], ⟨127, true, (32237/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [49, 63, 65, 35, 53, 14], ⟨347, false, (8181/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [49, 61, 21, 66, 86, 4, 32], ⟨67, true, (74561/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [50, 62, 22, 67, 66, 63, 20], ⟨678, true, (103241/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [44, 62, 63, 48, 30, 11, 69], ⟨457, true, (149657/1000000)⟩⟩, ⟨.polynomial 32, [10, 89, 78], ⟨24, true, (331577/1000000)⟩⟩, ⟨.polynomial 0, [6, 83, 73], ⟨39, true, (127877/250000)⟩⟩, ⟨.polynomial 33, [9, 85, 67], ⟨18, true, (355811/1000000)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (355811/1000000)⟩, ⟨39, true, (127877/250000)⟩, ⟨24, true, (331577/1000000)⟩, ⟨457, true, (149657/1000000)⟩, ⟨678, true, (103241/1000000)⟩, ⟨67, true, (74561/500000)⟩, ⟨347, false, (8181/15625)⟩, ⟨127, true, (32237/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [5, 85, 66], ⟨69, true, (167561/500000)⟩⟩, ⟨.polynomial 35, [82, 81, 16], ⟨245, true, (167739/500000)⟩⟩, ⟨.polynomial 36, [28, 9, 72], ⟨125, true, (337423/1000000)⟩⟩, ⟨.polynomial 37, [82, 80, 17], ⟨347, true, (157601/500000)⟩⟩, ⟨.polynomial 38, [83, 80, 15], ⟨349, true, (363103/1000000)⟩⟩, ⟨.polynomial 39, [55, 21, 73], ⟨138, true, (3309/10000)⟩⟩, ⟨.polynomial 40, [83, 22, 10], ⟨378, true, (79859/250000)⟩⟩, ⟨.polynomial 41, [23, 83, 32], ⟨389, true, (369757/1000000)⟩⟩]
def state45 : List Endpoint := [⟨389, true, (369757/1000000)⟩, ⟨378, true, (79859/250000)⟩, ⟨138, true, (3309/10000)⟩, ⟨349, true, (363103/1000000)⟩, ⟨347, true, (157601/500000)⟩, ⟨125, true, (337423/1000000)⟩, ⟨245, true, (167739/500000)⟩, ⟨69, true, (167561/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨389, true, (369757/1000000)⟩, ⟨378, true, (79859/250000)⟩, ⟨138, true, (3309/10000)⟩, ⟨349, true, (363103/1000000)⟩, ⟨347, true, (157601/500000)⟩, ⟨125, true, (337423/1000000)⟩, ⟨245, true, (167739/500000)⟩, ⟨69, true, (167561/500000)⟩, ⟨18, true, (355811/1000000)⟩, ⟨39, true, (127877/250000)⟩, ⟨24, true, (331577/1000000)⟩, ⟨457, true, (149657/1000000)⟩, ⟨347, false, (8181/15625)⟩, ⟨27, true, (150799/1000000)⟩, ⟨126, true, (42739/250000)⟩, ⟨26, true, (145577/1000000)⟩, ⟨467, true, (64601/500000)⟩, ⟨368, true, (24639/200000)⟩, ⟨236, true, (99343/1000000)⟩, ⟨478, true, (6523/50000)⟩, ⟨267, true, (27909/250000)⟩, ⟨134, false, (41523/62500)⟩, ⟨149, true, (2947/10000)⟩, ⟨14, true, (49387/200000)⟩, ⟨169, false, (245487/500000)⟩, ⟨489, true, (110021/1000000)⟩, ⟨136, true, (22941/200000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨145, false, (141969254699/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨345, false, (117269/250000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨89, false, (109363742139/125000000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (134179734983/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (224985596983/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 20, 21, 22, 24, 25, 26, 27, 29, 30, 38, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 42, [11, 48, 46], ⟨145, true, (335657/1000000)⟩⟩, ⟨.polynomial 44, [70, 3, 30, 60, 42], ⟨123, true, (1321/12500)⟩⟩, ⟨.polynomial 46, [71, 2, 11, 61, 43], ⟨239, true, (152701/1000000)⟩⟩, ⟨.polynomial 57, [26, 53, 70, 2, 43], ⟨148, true, (42251/250000)⟩⟩, ⟨.polynomial 5, [62, 50, 9, 52, 36], ⟨127, true, (128949/1000000)⟩⟩, ⟨.polynomial 58, [24, 23, 6, 62, 59, 25, 17], ⟨268, true, (2533/25000)⟩⟩, ⟨.polynomial 50, [10, 51, 57, 5, 9, 52, 41], ⟨479, true, (27177/250000)⟩⟩, ⟨.polynomial 52, [29, 24, 37, 54, 10, 51, 28], ⟨689, true, (153589/1000000)⟩⟩]
def state46 : List Endpoint := [⟨689, true, (153589/1000000)⟩, ⟨479, true, (27177/250000)⟩, ⟨268, true, (2533/25000)⟩, ⟨127, true, (128949/1000000)⟩, ⟨148, true, (42251/250000)⟩, ⟨239, true, (152701/1000000)⟩, ⟨123, true, (1321/12500)⟩, ⟨145, true, (335657/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 55, [56, 1, 51], ⟨149, true, (73677/250000)⟩⟩, ⟨.polynomial 30, [8], ⟨134, false, (664343/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 56, 74, 76, 20, 16, 68], ⟨247, true, (349063/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 57, 75, 77, 26, 67, 25], ⟨267, true, (6979/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [51, 58, 76, 78, 79, 62, 8], ⟨478, true, (65231/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [51, 5, 20, 75, 82, 72, 10], ⟨236, true, (49673/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [41, 30, 2, 71, 73, 68, 15], ⟨368, true, (123199/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [52, 59, 9, 29, 21, 14, 65], ⟨456, true, (18687/125000)⟩⟩]
def state47 : List Endpoint := [⟨456, true, (18687/125000)⟩, ⟨368, true, (123199/1000000)⟩, ⟨236, true, (49673/500000)⟩, ⟨478, true, (65231/500000)⟩, ⟨267, true, (6979/62500)⟩, ⟨247, true, (349063/1000000)⟩, ⟨134, false, (664343/1000000)⟩, ⟨149, true, (73677/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [53, 60, 10, 30, 5, 64, 3], ⟨467, true, (64609/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [29, 0, 70, 72, 86, 27, 30], ⟨26, true, (72821/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [30, 1, 71, 73, 16, 76, 13], ⟨126, true, (85483/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [53, 63, 4, 45, 22, 10, 44], ⟨469, true, (177107/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [53, 12, 72, 5, 49, 28, 83], ⟨16, true, (5307/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [53, 67, 69, 32, 57, 11], ⟨347, false, (523567/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [53, 65, 15, 70, 90, 1, 29], ⟨67, true, (14913/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [54, 66, 16, 71, 70, 67, 15], ⟨678, true, (51623/500000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (51623/500000)⟩, ⟨67, true, (14913/100000)⟩, ⟨347, false, (523567/1000000)⟩, ⟨16, true, (5307/31250)⟩, ⟨469, true, (177107/1000000)⟩, ⟨126, true, (85483/500000)⟩, ⟨26, true, (72821/500000)⟩, ⟨467, true, (64609/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨678, true, (51623/500000)⟩, ⟨67, true, (14913/100000)⟩, ⟨347, false, (523567/1000000)⟩, ⟨16, true, (5307/31250)⟩, ⟨469, true, (177107/1000000)⟩, ⟨126, true, (85483/500000)⟩, ⟨26, true, (72821/500000)⟩, ⟨467, true, (64609/500000)⟩, ⟨456, true, (18687/125000)⟩, ⟨368, true, (123199/1000000)⟩, ⟨236, true, (49673/500000)⟩, ⟨478, true, (65231/500000)⟩, ⟨267, true, (6979/62500)⟩, ⟨134, false, (664343/1000000)⟩, ⟨149, true, (73677/250000)⟩, ⟨145, true, (335657/1000000)⟩, ⟨169, false, (245487/500000)⟩, ⟨247, false, (697321/1000000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (85929/250000)⟩, ⟨149, false, (34371736523/62500000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (433723/500000)⟩, ⟨128, false, (26072801439/31250000000)⟩, ⟨15, false, (32520984263/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 23, 48, 51, 52, 53, 54, 55, 57, 59, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 26, 27, 18, 15, 8, 33], ⟨457, true, (29933/200000)⟩⟩, ⟨.polynomial 33, [4, 46, 29], ⟨18, true, (22239/62500)⟩⟩, ⟨.polynomial 34, [3, 46, 28], ⟨69, true, (33513/100000)⟩⟩, ⟨.polynomial 35, [44, 43, 11], ⟨245, true, (41937/125000)⟩⟩, ⟨.polynomial 37, [43, 41, 11], ⟨347, true, (157609/500000)⟩⟩, ⟨.polynomial 38, [44, 41, 9], ⟨349, true, (363107/1000000)⟩⟩, ⟨.polynomial 40, [43, 15, 6], ⟨378, true, (63889/200000)⟩⟩, ⟨.polynomial 42, [6, 39, 37], ⟨145, true, (67133/200000)⟩⟩]
def state49 : List Endpoint := [⟨145, true, (67133/200000)⟩, ⟨378, true, (63889/200000)⟩, ⟨349, true, (363107/1000000)⟩, ⟨347, true, (157609/500000)⟩, ⟨245, true, (41937/125000)⟩, ⟨69, true, (33513/100000)⟩, ⟨18, true, (22239/62500)⟩, ⟨457, true, (29933/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 58, [19, 18, 1, 49, 46, 20, 10], ⟨268, true, (101331/1000000)⟩⟩, ⟨.polynomial 50, [4, 38, 44, 1, 3, 39, 32], ⟨479, true, (108711/1000000)⟩⟩, ⟨.polynomial 52, [24, 19, 30, 41, 4, 38, 23], ⟨689, true, (76799/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [36, 41, 58, 60, 17, 51, 16], ⟨267, true, (55837/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [29, 19, 0, 53, 54, 50, 5], ⟨368, true, (77/625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [37, 41, 4, 18, 9, 5, 47], ⟨456, true, (74751/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [36, 3, 50, 1, 33, 12, 60], ⟨16, true, (42457/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [36, 42, 5, 47, 66, 0, 12], ⟨67, true, (37283/250000)⟩⟩]
def state50 : List Endpoint := [⟨67, true, (37283/250000)⟩, ⟨16, true, (42457/250000)⟩, ⟨456, true, (74751/500000)⟩, ⟨368, true, (77/625)⟩, ⟨267, true, (55837/500000)⟩, ⟨689, true, (76799/500000)⟩, ⟨479, true, (108711/1000000)⟩, ⟨268, true, (101331/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨67, true, (37283/250000)⟩, ⟨16, true, (42457/250000)⟩, ⟨456, true, (74751/500000)⟩, ⟨145, true, (67133/200000)⟩, ⟨169, false, (245487/500000)⟩, ⟨167, true, (100729/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 8, 32, 34, 42, 43, 44, 46, 47, 48, 49, 58, 59, 60, 61, 64, 66, 68] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 6, 7, 5, 3, 2, 12], ⟨457, true, (37417/250000)⟩⟩, ⟨.polynomial 33, [2, 17, 9], ⟨18, true, (88957/250000)⟩⟩, ⟨.polynomial 34, [2, 17, 8], ⟨69, true, (83783/250000)⟩⟩, ⟨.polynomial 42, [2, 14, 12], ⟨145, true, (83917/250000)⟩⟩, ⟨.polynomial 30, [0], ⟨134, false, (166083/250000)⟩⟩]
def state51 : List Endpoint := [⟨134, false, (166083/250000)⟩, ⟨145, true, (83917/250000)⟩, ⟨69, true, (83783/250000)⟩, ⟨18, true, (88957/250000)⟩, ⟨457, true, (37417/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-88957/250000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((166083/250000),[])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-83783/250000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation16
def factor16 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
def factor18 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
namespace CoordinateRelation20
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (88957/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((88957/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (166083/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((166083/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (83783/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((83783/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation16.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation16.rel.index facts true).getD [] = (CoordinateRelation16.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.rel.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation20.terms (by simpa [CoordinateRelation20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((125107/1000000),(29029/62500)), ((62013/500000),(549831/1000000)), ((26547/50000),(433693/500000)), ((42467/100000),(165271/200000)), ((26547/50000),(433693/500000)), ((96187/200000),(874893/1000000)), ((365807/1000000),(433693/500000)), ((3291/15625),(132417/200000)), ((6617/40000),(281923/500000)), ((2711/5000),(857021/1000000)), ((793233/1000000),1), ((125107/1000000),(109473/200000)), ((62013/500000),(54849/100000)), ((819101/1000000),1)]

def box0 : Box := [((25019/200000),(464511/1000000)), ((62013/500000),(550009/1000000)), ((132731/250000),(433723/500000)), ((42467/100000),(103297/125000)), ((132731/250000),(433723/500000)), ((480923/1000000),(174981/200000)), ((91399/250000),(433693/500000)), ((26321/125000),(6623/10000)), ((33083/200000),(281959/500000)), ((2711/5000),(214273/250000)), ((793223/1000000),1), ((125097/1000000),(273841/500000)), ((62013/500000),(109711/200000)), ((81909/100000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(273841/500000)⟩, ⟨1,5,true,(480923/1000000)⟩, ⟨2,12,false,(109711/200000)⟩, ⟨3,11,true,(125097/1000000)⟩, ⟨4,3,false,(103297/125000)⟩, ⟨5,6,false,(433693/500000)⟩, ⟨6,9,false,(214273/250000)⟩, ⟨7,9,true,(2711/5000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((25019/200000),(464511/1000000)), ((62013/500000),(274921/500000)), ((132731/250000),(433693/500000)), ((42467/100000),(103297/125000)), ((132731/250000),(433693/500000)), ((480923/1000000),(874893/1000000)), ((182871/500000),(433693/500000)), ((105303/500000),(331113/500000)), ((6617/40000),(281959/500000)), ((2711/5000),(214273/250000)), ((793223/1000000),1), ((125097/1000000),(273841/500000)), ((62013/500000),(109711/200000)), ((81909/100000),1)]
def cutGroup1 : List Cut := [⟨8,7,true,(105303/500000)⟩, ⟨9,8,true,(6617/40000)⟩, ⟨10,6,true,(182871/500000)⟩, ⟨11,7,false,(331113/500000)⟩, ⟨12,2,false,(433693/500000)⟩, ⟨13,4,false,(433693/500000)⟩, ⟨14,5,false,(874893/1000000)⟩, ⟨15,1,false,(274921/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125107/1000000),(29029/62500)), ((62013/500000),(274921/500000)), ((132731/250000),(433693/500000)), ((42467/100000),(103297/125000)), ((132731/250000),(433693/500000)), ((96187/200000),(874893/1000000)), ((182871/500000),(433693/500000)), ((105303/500000),(331113/500000)), ((6617/40000),(281953/500000)), ((2711/5000),(214273/250000)), ((793233/1000000),1), ((125097/1000000),(34211/62500)), ((62013/500000),(54849/100000)), ((819101/1000000),1)]
def cutGroup2 : List Cut := [⟨16,0,false,(29029/62500)⟩, ⟨17,8,false,(281953/500000)⟩, ⟨18,0,true,(125107/1000000)⟩, ⟨0,11,false,(34211/62500)⟩, ⟨19,10,true,(793233/1000000)⟩, ⟨19,13,true,(819101/1000000)⟩, ⟨1,5,true,(96187/200000)⟩, ⟨2,12,false,(54849/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125107/1000000),(29029/62500)), ((62013/500000),(274921/500000)), ((132731/250000),(433693/500000)), ((42467/100000),(165273/200000)), ((26547/50000),(433693/500000)), ((96187/200000),(874893/1000000)), ((365807/1000000),(433693/500000)), ((3291/15625),(132417/200000)), ((6617/40000),(281929/500000)), ((2711/5000),(857079/1000000)), ((793233/1000000),1), ((125107/1000000),(34211/62500)), ((62013/500000),(54849/100000)), ((819101/1000000),1)]
def cutGroup3 : List Cut := [⟨3,11,true,(125107/1000000)⟩, ⟨4,3,false,(165273/200000)⟩, ⟨6,9,false,(857079/1000000)⟩, ⟨8,7,true,(3291/15625)⟩, ⟨10,6,true,(365807/1000000)⟩, ⟨11,7,false,(132417/200000)⟩, ⟨16,4,true,(26547/50000)⟩, ⟨17,8,false,(281929/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨20,2,true,(26547/50000)⟩, ⟨0,11,false,(109473/200000)⟩, ⟨4,3,false,(165271/200000)⟩, ⟨6,9,false,(857021/1000000)⟩, ⟨15,1,false,(549831/1000000)⟩, ⟨17,8,false,(281923/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact coordinate_bounds p hbox hs hstate51


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpmmppm
