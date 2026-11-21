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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmppmm

/-! The scalar contradiction of the CR/SH route Rppmpmmppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmppmmm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1476981353/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-17361023903/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-27235840523/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((8598010249/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-34720259853/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-21986653587/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7566853467/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-41979/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-61583983621/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((50079909819/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-3177952141/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb20 := (Bracket.fact (8,1,7) false) :: tb19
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

def seeds : List Endpoint := [⟨189, false, (134081357093/200000000000)⟩, ⟨169, false, (268009953869/500000000000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨358, false, (459393/1000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨345, false, (459393/1000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨18, false, (738217/1000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨15, false, (25808804537/40000000000)⟩, ⟨49, false, (20213335143/25000000000)⟩, ⟨14, false, (738217/1000000)⟩, ⟨45, false, (32278330359/50000000000)⟩, ⟨38, false, (18873905361/40000000000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨28, false, (469928191759/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (540607/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨249, true, (191008117491/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (199531614627/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (7109880129/40000000000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨34, true, (17721669641/50000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (134081357093/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((134081357093/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (268009953869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((268009953869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (324730440183/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((324730440183/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (65682924763/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((65682924763/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (459393/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((459393/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (218391/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((218391/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (459393/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((459393/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (272624209427/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((272624209427/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218391/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218391/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (172931120681/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((172931120681/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (738217/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((738217/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (6917258961/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((6917258961/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (25808804537/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((25808804537/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (20213335143/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((20213335143/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (738217/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((738217/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (32278330359/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((32278330359/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (18873905361/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((18873905361/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (283460456567/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((283460456567/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (469928191759/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((469928191759/1000000000000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31609/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31609/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (540607/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-540607/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (191008117491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-191008117491/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (199531614627/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-199531614627/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (7109880129/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-7109880129/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (540607/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-540607/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (17721669641/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-17721669641/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(1,[124, 469]), (-1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(-1,[58, 279]), (-1,[589, 27]), (1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 3 4 5 6
def clause : Clause := [[(1,[345, 269]), (-1,[456, 239]), (-1,[356, 249]), (-1,[346, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [[(-1,[156, 279]), (-1,[167, 259]), (1,[567, 129]), (-1,[157, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(1,[16, 358]), (-1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 2 4 6 8
def clause : Clause := [[(-1,[246, 358]), (-1,[468, 235]), (1,[268, 345]), (-1,[248, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (-1,[469, 235]), (1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 6 0 5 8 9
def clause : Clause := [[(1,[58, 369]), (-1,[589, 36]), (-1,[89, 356]), (-1,[59, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 8 2 4 1 6
def clause : Clause := [[(1,[124, 368]), (-1,[146, 238]), (-1,[126, 348]), (-1,[246, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 5 0 2 7 9
def clause : Clause := [[(-1,[27, 459]), (-1,[279, 45]), (-1,[79, 245]), (1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 6 0 2 7 9
def clause : Clause := [[(1,[27, 169]), (-1,[279, 16]), (-1,[79, 126]), (-1,[29, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [[(-1,[245, 167]), (1,[456, 127]), (-1,[256, 147]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 1 7 3 4 5 6
def clause : Clause := [[(-1,[345, 167]), (1,[456, 137]), (-1,[356, 147]), (-1,[346, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (-1,[457, 68]), (-1,[57, 468]), (1,[47, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 8 9 0 3 5 6
def clause : Clause := [[(-1,[35, 689]), (-1,[356, 89]), (1,[56, 389]), (-1,[36, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,2,3,8,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (4,5,9,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,5,1,7,9⟩
def clause : Clause := [[(-1,[125, 279]), (1,[257, 129]), (-1,[259, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(1,[235, 367]), (-1,[236, 357]), (-1,[237, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,5,7,8,9⟩
def clause : Clause := [[(1,[357, 389]), (-1,[358, 379]), (-1,[359, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(-1,[245, 146]), (1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,2,4,7,9⟩
def clause : Clause := [[(-1,[245, 579]), (-1,[257, 459]), (1,[259, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(-1,[345, 579]), (-1,[357, 459]), (1,[359, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,3,4,5,7⟩
def clause : Clause := [[(-1,[346, 567]), (-1,[356, 467]), (1,[367, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(-1,[356, 169]), (-1,[136, 569]), (1,[369, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [[(-1,[237, 679]), (1,[267, 379]), (-1,[279, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(-1,[347, 579]), (1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(1,[357, 679]), (-1,[367, 579]), (-1,[379, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (-1,[147, 567]), (1,[467, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (1,[467, 179]), (-1,[479, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(1,[357, 249]), (-1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 4 1 6 7 9
def clause : Clause := [[(-1,[167, 249]), (-1,[679, 124]), (-1,[179, 246]), (1,[169, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 6 4 5 7 9
def clause : Clause := [[(1,[457, 269]), (-1,[579, 246]), (-1,[479, 256]), (-1,[459, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(-1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 7 3 5 1 6
def clause : Clause := [[(1,[135, 267]), (-1,[156, 237]), (-1,[136, 257]), (-1,[356, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(-1,[136, 279]), (-1,[169, 237]), (-1,[369, 127]), (1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 9 3 5 1 7
def clause : Clause := [[(-1,[135, 279]), (-1,[157, 239]), (-1,[137, 259]), (1,[357, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (-1,[279, 35]), (-1,[79, 235]), (1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 5 2 1 7 9
def clause : Clause := [[(-1,[127, 359]), (-1,[179, 235]), (-1,[279, 135]), (1,[129, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (-1,[179, 345]), (1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [[(-1,[24, 369]), (1,[249, 36]), (-1,[49, 236]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 3 6 0 4 5 9
def clause : Clause := [[(1,[45, 369]), (-1,[459, 36]), (-1,[59, 346]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(-1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 3 6 2 1 7 9
def clause : Clause := [[(-1,[127, 369]), (-1,[179, 236]), (-1,[279, 136]), (1,[129, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 6 4 5 7 9
def clause : Clause := [[(1,[457, 369]), (-1,[579, 346]), (-1,[479, 356]), (-1,[459, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 3 6 4 1 7 9
def clause : Clause := [[(-1,[147, 369]), (-1,[179, 346]), (1,[479, 136]), (-1,[149, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,7,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C68.terms (by simpa [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C69.terms (by
      have h := p.upper_area.1
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have h := p.upper_area.2
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 61, 26], ⟨16, false, (552217/1000000)⟩⟩, ⟨.polynomial 1, [9, 54, 37], ⟨126, false, (125391/250000)⟩⟩, ⟨.polynomial 2, [9, 52, 25], ⟨127, false, (359249/1000000)⟩⟩, ⟨.polynomial 3, [9, 49, 46], ⟨456, false, (273393/1000000)⟩⟩, ⟨.polynomial 4, [8, 47, 44], ⟨568, false, (273393/1000000)⟩⟩, ⟨.polynomial 5, [8, 45, 31], ⟨136, false, (47083/100000)⟩⟩, ⟨.polynomial 6, [6, 30, 29], ⟨789, false, (484407/1000000)⟩⟩, ⟨.polynomial 7, [83, 61, 81, 64, 27], ⟨123, true, (106073/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (106073/1000000)⟩, ⟨789, false, (484407/1000000)⟩, ⟨136, false, (47083/100000)⟩, ⟨568, false, (273393/1000000)⟩, ⟨456, false, (273393/1000000)⟩, ⟨127, false, (359249/1000000)⟩, ⟨126, false, (125391/250000)⟩, ⟨16, false, (552217/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 57, 81, 63, 26], ⟨239, true, (110429/1000000)⟩⟩, ⟨.polynomial 9, [85, 51, 80, 64, 25], ⟨235, true, (80771/500000)⟩⟩, ⟨.polynomial 10, [82, 53, 81, 56, 16], ⟨36, true, (22649/125000)⟩⟩, ⟨.polynomial 11, [3, 56, 66, 58, 14], ⟨234, true, (113281/1000000)⟩⟩, ⟨.polynomial 12, [59, 55, 58, 56, 18], ⟨136, true, (49987/200000)⟩⟩, ⟨.polynomial 13, [1, 49, 66, 60, 21], ⟨346, true, (110063/1000000)⟩⟩, ⟨.polynomial 14, [2, 48, 68, 59, 19], ⟨248, true, (110063/1000000)⟩⟩, ⟨.polynomial 15, [68, 48, 67, 51, 23], ⟨469, true, (131909/1000000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (131909/1000000)⟩, ⟨248, true, (110063/1000000)⟩, ⟨346, true, (110063/1000000)⟩, ⟨136, true, (49987/200000)⟩, ⟨234, true, (113281/1000000)⟩, ⟨36, true, (22649/125000)⟩, ⟨235, true, (80771/500000)⟩, ⟨239, true, (110429/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 53, 80, 64, 31], ⟨359, true, (198457/1000000)⟩⟩, ⟨.polynomial 17, [88, 47, 83, 61, 29], ⟨357, true, (77921/500000)⟩⟩, ⟨.polynomial 18, [83, 55, 82, 56, 33], ⟨589, true, (97681/1000000)⟩⟩, ⟨.polynomial 19, [5, 50, 62, 55, 13], ⟨456, true, (120329/1000000)⟩⟩, ⟨.polynomial 20, [80, 70, 79, 71, 13], ⟨27, true, (13391/125000)⟩⟩, ⟨.polynomial 21, [89, 2, 79, 59, 32], ⟨489, true, (106163/1000000)⟩⟩, ⟨.polynomial 22, [83, 44, 80, 48, 32], ⟨689, true, (122577/1000000)⟩⟩, ⟨.polynomial 23, [96, 60, 87, 75, 36], ⟨259, true, (163913/1000000)⟩⟩]
def state2 : List Endpoint := [⟨259, true, (163913/1000000)⟩, ⟨689, true, (122577/1000000)⟩, ⟨489, true, (106163/1000000)⟩, ⟨27, true, (13391/125000)⟩, ⟨456, true, (120329/1000000)⟩, ⟨589, true, (97681/1000000)⟩, ⟨357, true, (77921/500000)⟩, ⟨359, true, (198457/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [88, 2, 82, 61, 37], ⟨589, true, (116459/1000000)⟩⟩, ⟨.polynomial 25, [69, 78, 56, 13, 68, 79, 19], ⟨245, true, (31099/100000)⟩⟩, ⟨.polynomial 26, [91, 76, 1, 5, 90, 77, 35], ⟨257, true, (9211/62500)⟩⟩, ⟨.polynomial 27, [7, 18, 70, 79, 13, 3, 33], ⟨269, true, (145531/1000000)⟩⟩, ⟨.polynomial 28, [64, 78, 55, 80, 63, 0, 35], ⟨467, true, (4299/31250)⟩⟩, ⟨.polynomial 29, [60, 79, 56, 5, 59, 1, 36], ⟨567, true, (100367/1000000)⟩⟩, ⟨.polynomial 30, [105, 73, 83, 101, 99, 20, 36], ⟨26, true, (6207/31250)⟩⟩, ⟨.polynomial 31, [57, 102, 92, 75, 93, 74, 35], ⟨16, true, (275363/1000000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (275363/1000000)⟩, ⟨26, true, (6207/31250)⟩, ⟨567, true, (100367/1000000)⟩, ⟨467, true, (4299/31250)⟩, ⟨269, true, (145531/1000000)⟩, ⟨257, true, (9211/62500)⟩, ⟨245, true, (31099/100000)⟩, ⟨589, true, (116459/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [31, 36, 58, 103, 94, 75, 76], ⟨68, false, (328263/1000000)⟩⟩, ⟨.polynomial 32, [54, 104, 93, 76, 94, 15, 37], ⟨67, true, (19747/100000)⟩⟩, ⟨.polynomial 33, [88, 77, 70, 24, 87, 78, 40], ⟨126, true, (348043/1000000)⟩⟩, ⟨.polynomial 33, [89, 78, 71, 25, 88, 79, 33], ⟨345, true, (15939/50000)⟩⟩, ⟨.polynomial 34, [89, 78, 68, 26, 21, 79, 42], ⟨268, true, (22293/200000)⟩⟩, ⟨.polynomial 35, [90, 20, 21, 27, 89, 80, 43], ⟨269, true, (20487/125000)⟩⟩, ⟨.polynomial 36, [13, 27, 96, 81, 102, 78, 49], ⟨369, true, (129057/1000000)⟩⟩, ⟨.polynomial 37, [75, 94, 4, 84, 92, 80, 47], ⟨368, true, (96457/1000000)⟩⟩]
def state4 : List Endpoint := [⟨368, true, (96457/1000000)⟩, ⟨369, true, (129057/1000000)⟩, ⟨269, true, (20487/125000)⟩, ⟨268, true, (22293/200000)⟩, ⟨345, true, (15939/50000)⟩, ⟨126, true, (348043/1000000)⟩, ⟨67, true, (19747/100000)⟩, ⟨68, false, (328263/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨368, true, (96457/1000000)⟩, ⟨369, true, (129057/1000000)⟩, ⟨269, true, (20487/125000)⟩, ⟨268, true, (22293/200000)⟩, ⟨345, true, (15939/50000)⟩, ⟨126, true, (348043/1000000)⟩, ⟨67, true, (19747/100000)⟩, ⟨68, false, (328263/1000000)⟩, ⟨16, true, (275363/1000000)⟩, ⟨26, true, (6207/31250)⟩, ⟨567, true, (100367/1000000)⟩, ⟨467, true, (4299/31250)⟩, ⟨257, true, (9211/62500)⟩, ⟨245, true, (31099/100000)⟩, ⟨589, true, (116459/1000000)⟩, ⟨259, true, (163913/1000000)⟩, ⟨689, true, (122577/1000000)⟩, ⟨27, true, (13391/125000)⟩, ⟨359, true, (198457/1000000)⟩, ⟨346, true, (110063/1000000)⟩, ⟨136, true, (49987/200000)⟩, ⟨234, true, (113281/1000000)⟩, ⟨36, true, (22649/125000)⟩, ⟨235, true, (80771/500000)⟩, ⟨568, false, (273393/1000000)⟩, ⟨456, false, (273393/1000000)⟩, ⟨127, false, (359249/1000000)⟩, ⟨169, false, (268009953869/500000000000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨358, false, (459393/1000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨345, false, (459393/1000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨15, false, (25808804537/40000000000)⟩, ⟨49, false, (20213335143/25000000000)⟩, ⟨14, false, (738217/1000000)⟩, ⟨45, false, (32278330359/50000000000)⟩, ⟨38, false, (18873905361/40000000000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (540607/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (191008117491/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (7109880129/40000000000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 23, 26, 27, 28, 29, 30, 35, 36, 37, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 61, 63, 65, 66, 67, 68, 69, 70, 72, 75, 76, 77, 78, 79, 83, 84, 85, 87, 90, 92, 93, 94, 95, 96, 98, 99, 101, 103, 104, 106, 107, 109, 110, 111, 113, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [17, 55, 62, 76, 69, 13, 42], ⟨457, true, (24437/250000)⟩⟩, ⟨.polynomial 39, [24, 55, 59, 66, 68, 58, 32], ⟨256, true, (138937/1000000)⟩⟩, ⟨.polynomial 40, [64, 10, 71, 7, 80, 50, 29], ⟨27, true, (19571/125000)⟩⟩, ⟨.polynomial 41, [16, 51, 1, 56, 67, 54, 29], ⟨456, true, (140549/1000000)⟩⟩, ⟨.polynomial 41, [17, 52, 2, 57, 68, 55, 29], ⟨127, true, (184687/1000000)⟩⟩, ⟨.polynomial 42, [69, 50, 7, 58, 68, 53, 31], ⟨469, true, (165397/1000000)⟩⟩, ⟨.polynomial 43, [10, 54, 64, 59, 25, 57, 31], ⟨137, true, (35503/200000)⟩⟩, ⟨.polynomial 44, [83, 51, 6, 77, 80, 59, 31], ⟨47, true, (2507/20000)⟩⟩]
def state5 : List Endpoint := [⟨47, true, (2507/20000)⟩, ⟨137, true, (35503/200000)⟩, ⟨469, true, (165397/1000000)⟩, ⟨127, true, (184687/1000000)⟩, ⟨456, true, (140549/1000000)⟩, ⟨27, true, (19571/125000)⟩, ⟨256, true, (138937/1000000)⟩, ⟨457, true, (24437/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [12, 55, 65, 8, 67, 60, 39], ⟨568, true, (105451/1000000)⟩⟩, ⟨.polynomial 46, [88, 58, 32, 78, 86, 71, 52], ⟨379, true, (26793/250000)⟩⟩, ⟨.polynomial 47, [87, 26, 68, 78, 32, 24, 38], ⟨56, true, (2339/10000)⟩⟩, ⟨.polynomial 48, [20, 86, 75], ⟨24, true, (24039/62500)⟩⟩, ⟨.polynomial 49, [34, 87, 31], ⟨34, true, (76851/200000)⟩⟩, ⟨.polynomial 50, [2, 83, 4], ⟨58, true, (432351/1000000)⟩⟩, ⟨.polynomial 51, [20, 84, 58], ⟨78, true, (38347/100000)⟩⟩, ⟨.polynomial 52, [0, 84, 50], ⟨789, false, (194093/500000)⟩⟩]
def state6 : List Endpoint := [⟨789, false, (194093/500000)⟩, ⟨78, true, (38347/100000)⟩, ⟨58, true, (432351/1000000)⟩, ⟨34, true, (76851/200000)⟩, ⟨24, true, (24039/62500)⟩, ⟨56, true, (2339/10000)⟩, ⟨379, true, (26793/250000)⟩, ⟨568, true, (105451/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [80, 14, 12], ⟨245, true, (186243/500000)⟩⟩, ⟨.polynomial 54, [81, 22, 71], ⟨124, true, (720043/1000000)⟩⟩, ⟨.polynomial 54, [52, 82, 23], ⟨146, false, (432521/1000000)⟩⟩, ⟨.polynomial 55, [53, 14, 72], ⟨247, false, (595877/1000000)⟩⟩, ⟨.polynomial 56, [18, 23, 11], ⟨258, true, (355853/1000000)⟩⟩, ⟨.polynomial 57, [24, 23, 37], ⟨289, true, (198969/500000)⟩⟩, ⟨.polynomial 58, [41, 80, 18], ⟨345, true, (85903/250000)⟩⟩, ⟨.polynomial 59, [42, 24, 17], ⟨349, true, (404517/1000000)⟩⟩]
def state7 : List Endpoint := [⟨349, true, (404517/1000000)⟩, ⟨345, true, (85903/250000)⟩, ⟨289, true, (198969/500000)⟩, ⟨258, true, (355853/1000000)⟩, ⟨247, false, (595877/1000000)⟩, ⟨146, false, (432521/1000000)⟩, ⟨124, true, (720043/1000000)⟩, ⟨245, true, (186243/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 60, [82, 24, 15], ⟨358, true, (73727/250000)⟩⟩, ⟨.polynomial 61, [45, 25, 72], ⟨138, true, (13731/31250)⟩⟩, ⟨.polynomial 62, [79, 37, 74], ⟨146, true, (20223/62500)⟩⟩, ⟨.polynomial 62, [8, 80, 75], ⟨467, false, (246521/1000000)⟩⟩, ⟨.polynomial 63, [79, 38, 76], ⟨156, true, (286367/1000000)⟩⟩, ⟨.polynomial 64, [38, 36], ⟨28, true, (16861/125000)⟩⟩, ⟨.polynomial 65, [13, 10], ⟨457, true, (486/3125)⟩⟩, ⟨.polynomial 66, [77, 12], ⟨149, true, (161039/1000000)⟩⟩]
def state8 : List Endpoint := [⟨149, true, (161039/1000000)⟩, ⟨457, true, (486/3125)⟩, ⟨28, true, (16861/125000)⟩, ⟨156, true, (286367/1000000)⟩, ⟨467, false, (246521/1000000)⟩, ⟨146, true, (20223/62500)⟩, ⟨138, true, (13731/31250)⟩, ⟨358, true, (73727/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨149, true, (161039/1000000)⟩, ⟨457, true, (486/3125)⟩, ⟨28, true, (16861/125000)⟩, ⟨156, true, (286367/1000000)⟩, ⟨467, false, (246521/1000000)⟩, ⟨146, true, (20223/62500)⟩, ⟨138, true, (13731/31250)⟩, ⟨358, true, (73727/250000)⟩, ⟨349, true, (404517/1000000)⟩, ⟨345, true, (85903/250000)⟩, ⟨289, true, (198969/500000)⟩, ⟨258, true, (355853/1000000)⟩, ⟨146, false, (432521/1000000)⟩, ⟨124, true, (720043/1000000)⟩, ⟨245, true, (186243/500000)⟩, ⟨789, false, (194093/500000)⟩, ⟨78, true, (38347/100000)⟩, ⟨58, true, (432351/1000000)⟩, ⟨34, true, (76851/200000)⟩, ⟨24, true, (24039/62500)⟩, ⟨56, true, (2339/10000)⟩, ⟨379, true, (26793/250000)⟩, ⟨568, true, (105451/1000000)⟩, ⟨47, true, (2507/20000)⟩, ⟨137, true, (35503/200000)⟩, ⟨127, true, (184687/1000000)⟩, ⟨27, true, (19571/125000)⟩, ⟨256, true, (138937/1000000)⟩, ⟨268, true, (22293/200000)⟩, ⟨126, true, (348043/1000000)⟩, ⟨67, true, (19747/100000)⟩, ⟨467, true, (4299/31250)⟩, ⟨257, true, (9211/62500)⟩, ⟨589, true, (116459/1000000)⟩, ⟨259, true, (163913/1000000)⟩, ⟨359, true, (198457/1000000)⟩, ⟨234, true, (113281/1000000)⟩, ⟨235, true, (80771/500000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨358, false, (459393/1000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨345, false, (459393/1000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨15, false, (25808804537/40000000000)⟩, ⟨49, false, (20213335143/25000000000)⟩, ⟨14, false, (738217/1000000)⟩, ⟨45, false, (32278330359/50000000000)⟩, ⟨38, false, (18873905361/40000000000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (540607/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 35, 37, 38, 43, 44, 46, 47, 50, 53, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 100, 101, 102, 103, 104, 105, 106, 109, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 67, [36], ⟨123, true, (113281/1000000)⟩⟩, ⟨.polynomial 68, [78], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 69, [69], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 70, [12], ⟨135, false, (164097/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [56, 72, 76, 30, 6, 49], ⟨78, false, (111769/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [57, 73, 77, 31, 22, 16, 38], ⟨578, true, (4151/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [58, 74, 78, 32, 77, 16], ⟨789, true, (1433/8000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 67, 81, 30, 82, 68, 65], ⟨579, true, (7277/62500)⟩⟩]
def state9 : List Endpoint := [⟨579, true, (7277/62500)⟩, ⟨789, true, (1433/8000)⟩, ⟨578, true, (4151/20000)⟩, ⟨78, false, (111769/200000)⟩, ⟨135, false, (164097/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (113281/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [55, 67, 82, 84, 87, 45, 7], ⟨237, true, (52901/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 68, 83, 85, 28, 23, 22], ⟨247, true, (424331/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [57, 69, 84, 86, 28, 19, 77], ⟨347, true, (399973/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 33, 84, 31, 90, 48, 81], ⟨236, true, (25093/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 65, 85, 42, 29, 6], ⟨568, true, (13311/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [8, 66, 86, 43, 88, 5, 46], ⟨569, true, (28699/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [9, 67, 87, 44, 85, 7], ⟨689, true, (1453/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [59, 20, 44, 84, 59], ⟨246, false, (201953/1000000)⟩⟩]
def state10 : List Endpoint := [⟨246, false, (201953/1000000)⟩, ⟨689, true, (1453/10000)⟩, ⟨569, true, (28699/200000)⟩, ⟨568, true, (13311/125000)⟩, ⟨236, true, (25093/250000)⟩, ⟨347, true, (399973/1000000)⟩, ⟨247, true, (424331/1000000)⟩, ⟨237, true, (52901/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [60, 21, 45, 85, 60], ⟨126, false, (114249/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [61, 22, 46, 86, 53, 84], ⟨346, true, (57921/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [62, 23, 47, 87, 17, 59], ⟨136, false, (415037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 24, 48, 88, 89, 85, 25], ⟨368, true, (129877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [64, 25, 49, 89, 34, 83], ⟨456, true, (151429/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [64, 75, 89, 46, 58, 86, 56], ⟨357, true, (2387/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [65, 76, 90, 47, 49, 25, 8], ⟨567, true, (165627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [65, 2, 87, 5, 41, 101], ⟨36, true, (21411/100000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (21411/100000)⟩, ⟨567, true, (165627/1000000)⟩, ⟨357, true, (2387/10000)⟩, ⟨456, true, (151429/1000000)⟩, ⟨368, true, (129877/1000000)⟩, ⟨136, false, (415037/1000000)⟩, ⟨346, true, (57921/500000)⟩, ⟨126, false, (114249/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨36, true, (21411/100000)⟩, ⟨567, true, (165627/1000000)⟩, ⟨357, true, (2387/10000)⟩, ⟨456, true, (151429/1000000)⟩, ⟨368, true, (129877/1000000)⟩, ⟨136, false, (415037/1000000)⟩, ⟨346, true, (57921/500000)⟩, ⟨126, false, (114249/250000)⟩, ⟨246, false, (201953/1000000)⟩, ⟨689, true, (1453/10000)⟩, ⟨568, true, (13311/125000)⟩, ⟨236, true, (25093/250000)⟩, ⟨347, true, (399973/1000000)⟩, ⟨247, true, (424331/1000000)⟩, ⟨237, true, (52901/500000)⟩, ⟨579, true, (7277/62500)⟩, ⟨789, true, (1433/8000)⟩, ⟨578, true, (4151/20000)⟩, ⟨135, false, (164097/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (161039/1000000)⟩, ⟨457, true, (486/3125)⟩, ⟨467, false, (246521/1000000)⟩, ⟨146, true, (20223/62500)⟩, ⟨358, true, (73727/250000)⟩, ⟨349, true, (404517/1000000)⟩, ⟨345, true, (85903/250000)⟩, ⟨146, false, (432521/1000000)⟩, ⟨124, true, (720043/1000000)⟩, ⟨789, false, (194093/500000)⟩, ⟨78, true, (38347/100000)⟩, ⟨24, true, (24039/62500)⟩, ⟨379, true, (26793/250000)⟩, ⟨137, true, (35503/200000)⟩, ⟨256, true, (138937/1000000)⟩, ⟨268, true, (22293/200000)⟩, ⟨126, true, (348043/1000000)⟩, ⟨467, true, (4299/31250)⟩, ⟨257, true, (9211/62500)⟩, ⟨259, true, (163913/1000000)⟩, ⟨359, true, (198457/1000000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨358, false, (459393/1000000)⟩, ⟨345, false, (459393/1000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨49, false, (20213335143/25000000000)⟩, ⟨45, false, (32278330359/50000000000)⟩, ⟨38, false, (18873905361/40000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (540607/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 28, 29, 31, 32, 33, 36, 37, 39, 40, 43, 45, 48, 51, 52, 53, 55, 56, 58, 59, 62, 63, 64, 66, 67, 68, 72, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 100, 102, 103] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [45, 3, 61, 6, 14, 13, 39], ⟨267, true, (5649/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [46, 4, 62, 7, 65, 63], ⟨136, true, (55363/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,7, true⟩, [47, 5, 63, 8, 14, 4], ⟨367, true, (70581/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [48, 6, 64, 9, 29, 44], ⟨369, true, (65967/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,5, true⟩, [49, 7, 65, 10, 49], ⟨456, false, (250551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [50, 8, 66, 11, 23, 24], ⟨156, false, (419939/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [24, 62, 40, 8, 50, 49], ⟨378, false, (127593/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 7,9, true⟩, [51, 17, 11, 68, 40, 22, 23], ⟨679, true, (31089/250000)⟩⟩]
def state12 : List Endpoint := [⟨679, true, (31089/250000)⟩, ⟨378, false, (127593/250000)⟩, ⟨156, false, (419939/1000000)⟩, ⟨456, false, (250551/1000000)⟩, ⟨369, true, (65967/500000)⟩, ⟨367, true, (70581/500000)⟩, ⟨136, true, (55363/200000)⟩, ⟨267, true, (5649/31250)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [1, 59, 12, 5, 35, 30, 67], ⟨456, true, (9661/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, true⟩, [2, 60, 13, 6, 34, 26], ⟨568, true, (53277/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [38, 64, 48, 67, 57, 18], ⟨247, false, (541323/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [39, 65, 49, 68, 40, 48], ⟨127, true, (114829/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [40, 66, 50, 69, 78, 19], ⟨267, false, (9619/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [41, 67, 51, 70, 40, 31, 74], ⟨357, false, (140119/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, true⟩, [42, 68, 52, 71, 20, 19], ⟨367, false, (3307/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [43, 69, 53, 72, 36, 67], ⟨179, true, (11827/125000)⟩⟩]
def state13 : List Endpoint := [⟨179, true, (11827/125000)⟩, ⟨367, false, (3307/15625)⟩, ⟨357, false, (140119/500000)⟩, ⟨267, false, (9619/40000)⟩, ⟨127, true, (114829/500000)⟩, ⟨247, false, (541323/1000000)⟩, ⟨568, true, (53277/500000)⟩, ⟨456, true, (9661/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [10, 70, 17, 72, 86, 36, 16], ⟨37, true, (312009/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [11, 71, 18, 73, 36, 12], ⟨457, false, (112977/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,6, true⟩, [12, 72, 19, 74, 9, 42], ⟨467, true, (3237/20000)⟩⟩, ⟨.polynomial 71, [2, 87, 52], ⟨39, true, (512181/1000000)⟩⟩, ⟨.polynomial 72, [89, 88, 35], ⟨59, true, (9451/31250)⟩⟩, ⟨.polynomial 73, [87, 56, 12], ⟨245, true, (386513/1000000)⟩⟩, ⟨.polynomial 1, [88, 59, 46], ⟨124, true, (764611/1000000)⟩⟩, ⟨.polynomial 74, [89, 22, 4], ⟨247, true, (217809/500000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (217809/500000)⟩, ⟨124, true, (764611/1000000)⟩, ⟨245, true, (386513/1000000)⟩, ⟨59, true, (9451/31250)⟩, ⟨39, true, (512181/1000000)⟩, ⟨467, true, (3237/20000)⟩, ⟨457, false, (112977/500000)⟩, ⟨37, true, (312009/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [63, 12, 80], ⟨125, true, (235017/500000)⟩⟩, ⟨.polynomial 76, [24, 61, 76], ⟨278, true, (385233/1000000)⟩⟩, ⟨.polynomial 3, [32, 87, 17], ⟨345, true, (181709/500000)⟩⟩, ⟨.polynomial 77, [33, 25, 51], ⟨134, true, (28649/40000)⟩⟩, ⟨.polynomial 78, [34, 25, 9], ⟨347, true, (209427/500000)⟩⟩, ⟨.polynomial 4, [90, 33, 19], ⟨358, true, (329431/1000000)⟩⟩, ⟨.polynomial 5, [28, 34, 83], ⟨138, true, (124923/250000)⟩⟩, ⟨.polynomial 79, [28, 35, 82], ⟨378, true, (364039/1000000)⟩⟩]
def state15 : List Endpoint := [⟨378, true, (364039/1000000)⟩, ⟨138, true, (124923/250000)⟩, ⟨358, true, (329431/1000000)⟩, ⟨347, true, (209427/500000)⟩, ⟨134, true, (28649/40000)⟩, ⟨345, true, (181709/500000)⟩, ⟨278, true, (385233/1000000)⟩, ⟨125, true, (235017/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨378, true, (364039/1000000)⟩, ⟨138, true, (124923/250000)⟩, ⟨358, true, (329431/1000000)⟩, ⟨347, true, (209427/500000)⟩, ⟨134, true, (28649/40000)⟩, ⟨345, true, (181709/500000)⟩, ⟨278, true, (385233/1000000)⟩, ⟨125, true, (235017/500000)⟩, ⟨247, true, (217809/500000)⟩, ⟨124, true, (764611/1000000)⟩, ⟨245, true, (386513/1000000)⟩, ⟨59, true, (9451/31250)⟩, ⟨39, true, (512181/1000000)⟩, ⟨467, true, (3237/20000)⟩, ⟨457, false, (112977/500000)⟩, ⟨37, true, (312009/1000000)⟩, ⟨179, true, (11827/125000)⟩, ⟨367, false, (3307/15625)⟩, ⟨357, false, (140119/500000)⟩, ⟨267, false, (9619/40000)⟩, ⟨127, true, (114829/500000)⟩, ⟨247, false, (541323/1000000)⟩, ⟨679, true, (31089/250000)⟩, ⟨156, false, (419939/1000000)⟩, ⟨456, false, (250551/1000000)⟩, ⟨369, true, (65967/500000)⟩, ⟨267, true, (5649/31250)⟩, ⟨567, true, (165627/1000000)⟩, ⟨357, true, (2387/10000)⟩, ⟨368, true, (129877/1000000)⟩, ⟨136, false, (415037/1000000)⟩, ⟨346, true, (57921/500000)⟩, ⟨126, false, (114249/250000)⟩, ⟨689, true, (1453/10000)⟩, ⟨236, true, (25093/250000)⟩, ⟨579, true, (7277/62500)⟩, ⟨135, false, (164097/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨457, true, (486/3125)⟩, ⟨467, false, (246521/1000000)⟩, ⟨146, false, (432521/1000000)⟩, ⟨789, false, (194093/500000)⟩, ⟨78, true, (38347/100000)⟩, ⟨24, true, (24039/62500)⟩, ⟨379, true, (26793/250000)⟩, ⟨126, true, (348043/1000000)⟩, ⟨259, true, (163913/1000000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨345, false, (459393/1000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨49, false, (20213335143/25000000000)⟩, ⟨45, false, (32278330359/50000000000)⟩, ⟨38, false, (18873905361/40000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (540607/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 31, 33, 34, 36, 37, 38, 39, 41, 43, 47, 50, 51, 52, 54, 55, 60, 62, 63, 64, 65, 69, 72, 74, 75, 77, 78, 79, 80, 81, 82, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [29, 25, 33], ⟨389, true, (407111/1000000)⟩⟩, ⟨.polynomial 81, [60, 14, 57], ⟨146, true, (6957/20000)⟩⟩, ⟨.polynomial 82, [60, 29, 58], ⟨156, true, (351627/1000000)⟩⟩, ⟨.polynomial 83, [59, 19, 25], ⟨169, true, (77993/250000)⟩⟩, ⟨.polynomial 84, [11, 69, 51, 24, 55], ⟨257, true, (149211/1000000)⟩⟩, ⟨.polynomial 85, [76, 6, 43, 72, 60], ⟨123, true, (76739/500000)⟩⟩, ⟨.polynomial 86, [77, 6, 21, 73, 61], ⟨237, true, (133247/1000000)⟩⟩, ⟨.polynomial 87, [78, 6, 19, 74, 62], ⟨239, true, (18119/100000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (18119/100000)⟩, ⟨237, true, (133247/1000000)⟩, ⟨123, true, (76739/500000)⟩, ⟨257, true, (149211/1000000)⟩, ⟨169, true, (77993/250000)⟩, ⟨156, true, (351627/1000000)⟩, ⟨146, true, (6957/20000)⟩, ⟨389, true, (407111/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [2, 72, 75, 12, 57], ⟨234, true, (6157/50000)⟩⟩, ⟨.polynomial 88, [43, 37, 2, 71, 26], ⟨235, true, (171751/1000000)⟩⟩, ⟨.polynomial 12, [14, 72, 41, 73, 60], ⟨136, true, (140657/500000)⟩⟩, ⟨.polynomial 89, [29, 59, 13, 56, 11], ⟨359, false, (402973/1000000)⟩⟩, ⟨.polynomial 90, [22, 10, 78, 73, 64], ⟨456, true, (20921/125000)⟩⟩, ⟨.polynomial 91, [83, 52, 82, 18, 31], ⟨45, true, (420617/1000000)⟩⟩, ⟨.polynomial 16, [84, 74, 25, 19, 68], ⟨359, true, (248131/1000000)⟩⟩, ⟨.polynomial 92, [85, 50, 84, 0, 33], ⟨59, true, (306953/1000000)⟩⟩]
def state17 : List Endpoint := [⟨59, true, (306953/1000000)⟩, ⟨359, true, (248131/1000000)⟩, ⟨45, true, (420617/1000000)⟩, ⟨456, true, (20921/125000)⟩, ⟨359, false, (402973/1000000)⟩, ⟨136, true, (140657/500000)⟩, ⟨235, true, (171751/1000000)⟩, ⟨234, true, (6157/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨59, true, (306953/1000000)⟩, ⟨45, true, (420617/1000000)⟩, ⟨456, true, (20921/125000)⟩, ⟨359, false, (402973/1000000)⟩, ⟨136, true, (140657/500000)⟩, ⟨235, true, (171751/1000000)⟩, ⟨234, true, (6157/50000)⟩, ⟨239, true, (18119/100000)⟩, ⟨237, true, (133247/1000000)⟩, ⟨257, true, (149211/1000000)⟩, ⟨169, true, (77993/250000)⟩, ⟨156, true, (351627/1000000)⟩, ⟨146, true, (6957/20000)⟩, ⟨347, true, (209427/500000)⟩, ⟨134, true, (28649/40000)⟩, ⟨345, true, (181709/500000)⟩, ⟨278, true, (385233/1000000)⟩, ⟨247, true, (217809/500000)⟩, ⟨124, true, (764611/1000000)⟩, ⟨245, true, (386513/1000000)⟩, ⟨467, true, (3237/20000)⟩, ⟨457, false, (112977/500000)⟩, ⟨357, false, (140119/500000)⟩, ⟨267, false, (9619/40000)⟩, ⟨247, false, (541323/1000000)⟩, ⟨679, true, (31089/250000)⟩, ⟨156, false, (419939/1000000)⟩, ⟨456, false, (250551/1000000)⟩, ⟨267, true, (5649/31250)⟩, ⟨567, true, (165627/1000000)⟩, ⟨357, true, (2387/10000)⟩, ⟨136, false, (415037/1000000)⟩, ⟨126, false, (114249/250000)⟩, ⟨236, true, (25093/250000)⟩, ⟨579, true, (7277/62500)⟩, ⟨135, false, (164097/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨467, false, (246521/1000000)⟩, ⟨146, false, (432521/1000000)⟩, ⟨789, false, (194093/500000)⟩, ⟨78, true, (38347/100000)⟩, ⟨24, true, (24039/62500)⟩, ⟨126, true, (348043/1000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨49, false, (20213335143/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (540607/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨35, true, (540607/1000000)⟩]
theorem retainChecked18 : references state17 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 19, 20, 21, 22, 24, 25, 26, 29, 30, 34, 35, 37, 38, 39, 40, 42, 43, 44, 46, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 67, 69, 72, 73, 75, 76, 78, 79, 81, 82, 84, 86] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [19, 34, 9, 49, 21], ⟨259, true, (13029/50000)⟩⟩, ⟨.polynomial 94, [16, 48, 52, 50, 4], ⟨145, true, (41727/200000)⟩⟩, ⟨.polynomial 95, [17, 36, 32, 51, 23], ⟨359, true, (35689/125000)⟩⟩, ⟨.polynomial 95, [18, 37, 33, 52, 6], ⟨457, true, (160091/1000000)⟩⟩, ⟨.polynomial 96, [6, 51, 53, 15, 40], ⟨569, true, (157733/1000000)⟩⟩, ⟨.polynomial 97, [23, 51, 48, 53, 44], ⟨127, true, (239241/1000000)⟩⟩, ⟨.polynomial 98, [20, 52, 10, 54, 45], ⟨137, true, (214489/1000000)⟩⟩, ⟨.polynomial 99, [40, 19, 60, 11, 39], ⟨346, true, (8353/62500)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (8353/62500)⟩, ⟨137, true, (214489/1000000)⟩, ⟨127, true, (239241/1000000)⟩, ⟨569, true, (157733/1000000)⟩, ⟨457, true, (160091/1000000)⟩, ⟨359, true, (35689/125000)⟩, ⟨145, true, (41727/200000)⟩, ⟨259, true, (13029/50000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 100, [41, 19, 51, 58, 39], ⟨256, true, (6521/40000)⟩⟩, ⟨.polynomial 19, [1, 20, 59, 21, 36], ⟨136, true, (316679/1000000)⟩⟩, ⟨.polynomial 101, [2, 39, 60, 30, 37], ⟨367, true, (148423/1000000)⟩⟩, ⟨.polynomial 102, [61, 21, 1, 6, 37], ⟨369, true, (188037/1000000)⟩⟩, ⟨.polynomial 20, [53, 64, 66, 28, 52], ⟨27, true, (92081/500000)⟩⟩, ⟨.polynomial 103, [21, 38, 65, 2, 36], ⟨379, true, (25261/200000)⟩⟩, ⟨.polynomial 104, [27, 48, 0, 10, 36], ⟨479, true, (246177/1000000)⟩⟩, ⟨.polynomial 105, [4, 49, 1, 44, 37], ⟨679, true, (27263/200000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (27263/200000)⟩, ⟨479, true, (246177/1000000)⟩, ⟨379, true, (25261/200000)⟩, ⟨27, true, (92081/500000)⟩, ⟨369, true, (188037/1000000)⟩, ⟨367, true, (148423/1000000)⟩, ⟨136, true, (316679/1000000)⟩, ⟨256, true, (6521/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 106, [12, 62, 64, 45, 54], ⟨157, true, (122877/1000000)⟩⟩, ⟨.polynomial 107, [65, 1, 2, 63, 55], ⟨179, true, (28859/200000)⟩⟩, ⟨.polynomial 25, [69, 71, 29, 24, 68, 36, 49], ⟨245, true, (79359/200000)⟩⟩, ⟨.polynomial 108, [53, 25, 5, 0, 16, 36, 41], ⟨249, true, (134763/200000)⟩⟩, ⟨.polynomial 109, [66, 0, 4, 38, 2, 73, 44], ⟨169, true, (66619/200000)⟩⟩, ⟨.polynomial 110, [55, 74, 6, 12, 70, 49, 42], ⟨269, true, (299939/1000000)⟩⟩, ⟨.polynomial 111, [23, 74, 71, 9, 22, 39, 67], ⟨257, true, (117471/500000)⟩⟩, ⟨.polynomial 112, [34, 31, 13, 0, 73, 17, 46], ⟨135, true, (596751/1000000)⟩⟩]
def state20 : List Endpoint := [⟨135, true, (596751/1000000)⟩, ⟨257, true, (117471/500000)⟩, ⟨269, true, (299939/1000000)⟩, ⟨169, true, (66619/200000)⟩, ⟨249, true, (134763/200000)⟩, ⟨245, true, (79359/200000)⟩, ⟨179, true, (28859/200000)⟩, ⟨157, true, (122877/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨135, true, (596751/1000000)⟩, ⟨257, true, (117471/500000)⟩, ⟨269, true, (299939/1000000)⟩, ⟨169, true, (66619/200000)⟩, ⟨249, true, (134763/200000)⟩, ⟨179, true, (28859/200000)⟩, ⟨157, true, (122877/1000000)⟩, ⟨379, true, (25261/200000)⟩, ⟨27, true, (92081/500000)⟩, ⟨369, true, (188037/1000000)⟩, ⟨136, true, (316679/1000000)⟩, ⟨346, true, (8353/62500)⟩, ⟨137, true, (214489/1000000)⟩, ⟨127, true, (239241/1000000)⟩, ⟨359, true, (35689/125000)⟩, ⟨145, true, (41727/200000)⟩, ⟨259, true, (13029/50000)⟩, ⟨59, true, (306953/1000000)⟩, ⟨45, true, (420617/1000000)⟩, ⟨235, true, (171751/1000000)⟩, ⟨239, true, (18119/100000)⟩, ⟨237, true, (133247/1000000)⟩, ⟨156, true, (351627/1000000)⟩, ⟨146, true, (6957/20000)⟩, ⟨134, true, (28649/40000)⟩, ⟨247, true, (217809/500000)⟩, ⟨124, true, (764611/1000000)⟩, ⟨457, false, (112977/500000)⟩, ⟨357, false, (140119/500000)⟩, ⟨267, false, (9619/40000)⟩, ⟨126, false, (114249/250000)⟩, ⟨236, true, (25093/250000)⟩, ⟨579, true, (7277/62500)⟩, ⟨135, false, (164097/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨467, false, (246521/1000000)⟩, ⟨24, true, (24039/62500)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨49, false, (20213335143/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨35, true, (540607/1000000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 14, 16, 17, 18, 21, 22, 23, 24, 25, 29, 31, 32, 35, 36, 38, 41, 42, 45, 46, 47, 56, 57, 58, 59, 61, 62, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 112, [33, 29, 22, 21, 43, 13, 1], ⟨136, false, (9443/25000)⟩⟩, ⟨.polynomial 112, [34, 30, 23, 22, 44, 14, 11], ⟨257, false, (70057/250000)⟩⟩, ⟨.polynomial 113, [12, 46, 5, 23, 11, 15, 31], ⟨139, true, (49411/100000)⟩⟩, ⟨.polynomial 114, [18, 47, 43, 28, 45, 16, 1], ⟨149, true, (293207/1000000)⟩⟩, ⟨.polynomial 115, [4, 48, 10, 24, 16, 20, 41], ⟨357, true, (245123/1000000)⟩⟩, ⟨.polynomial 28, [40, 42, 28, 49, 46, 7, 44], ⟨249, false, (24923/31250)⟩⟩, ⟨.polynomial 28, [29, 50, 45, 10, 47, 8, 43], ⟨467, true, (112709/500000)⟩⟩, ⟨.polynomial 116, [15, 21, 51, 54, 53, 26, 35], ⟨29, true, (424031/1000000)⟩⟩]
def state21 : List Endpoint := [⟨29, true, (424031/1000000)⟩, ⟨467, true, (112709/500000)⟩, ⟨249, false, (24923/31250)⟩, ⟨357, true, (245123/1000000)⟩, ⟨149, true, (293207/1000000)⟩, ⟨139, true, (49411/100000)⟩, ⟨257, false, (70057/250000)⟩, ⟨136, false, (9443/25000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 117, [53, 3, 1, 27, 33, 51, 37], ⟨345, true, (424263/1000000)⟩⟩, ⟨.polynomial 118, [46, 37, 22, 23, 14, 28, 53], ⟨135, false, (642047/1000000)⟩⟩, ⟨.polynomial 118, [23, 24, 15, 29, 54, 10, 38], ⟨129, true, (66277/125000)⟩⟩, ⟨.polynomial 118, [24, 25, 16, 30, 55, 11, 48], ⟨357, true, (4258/15625)⟩⟩, ⟨.polynomial 119, [53, 26, 17, 3, 8, 0, 2], ⟨479, true, (52231/200000)⟩⟩, ⟨.polynomial 120, [51, 3, 55, 47, 30, 37, 10], ⟨45, false, (553161/1000000)⟩⟩, ⟨.polynomial 120, [32, 11, 56, 48, 31, 38, 4], ⟨49, true, (70653/100000)⟩⟩, ⟨.polynomial 121, [51, 24, 0, 46, 7, 26, 9], ⟨36, true, (250659/1000000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (250659/1000000)⟩, ⟨49, true, (70653/100000)⟩, ⟨45, false, (553161/1000000)⟩, ⟨479, true, (52231/200000)⟩, ⟨357, true, (4258/15625)⟩, ⟨129, true, (66277/125000)⟩, ⟨135, false, (642047/1000000)⟩, ⟨345, true, (424263/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨36, true, (250659/1000000)⟩, ⟨49, true, (70653/100000)⟩, ⟨45, false, (553161/1000000)⟩, ⟨479, true, (52231/200000)⟩, ⟨129, true, (66277/125000)⟩, ⟨249, false, (24923/31250)⟩, ⟨149, true, (293207/1000000)⟩, ⟨136, false, (9443/25000)⟩, ⟨179, true, (28859/200000)⟩, ⟨379, true, (25261/200000)⟩, ⟨346, true, (8353/62500)⟩, ⟨137, true, (214489/1000000)⟩, ⟨127, true, (239241/1000000)⟩, ⟨59, true, (306953/1000000)⟩, ⟨237, true, (133247/1000000)⟩, ⟨146, true, (6957/20000)⟩, ⟨124, true, (764611/1000000)⟩, ⟨457, false, (112977/500000)⟩, ⟨357, false, (140119/500000)⟩, ⟨126, false, (114249/250000)⟩, ⟨236, true, (25093/250000)⟩, ⟨579, true, (7277/62500)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 10, 12, 15, 21, 23, 27, 28, 29, 33, 37, 39, 42, 43, 44, 46, 47, 48, 53, 56, 57, 58, 59, 60, 61] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 122, [25, 0, 13, 10, 1, 26, 2], ⟨369, true, (235089/1000000)⟩⟩, ⟨.polynomial 123, [6, 8, 7, 21, 5, 11, 17], ⟨369, false, (131409/500000)⟩⟩, ⟨.polynomial 123, [18, 1, 8, 22, 6, 12, 7], ⟨136, true, (10973/31250)⟩⟩, ⟨.polynomial 124, [15, 2, 11, 23, 30, 0, 25], ⟨367, true, (47401/250000)⟩⟩, ⟨.polynomial 125, [27, 14, 10, 30, 29, 1, 2], ⟨145, true, (275297/1000000)⟩⟩, ⟨.polynomial 126, [26, 15, 8, 31, 30, 1, 22], ⟨369, true, (127197/500000)⟩⟩, ⟨.polynomial 126, [23, 4, 27, 16, 31, 2, 32], ⟨479, false, (281621/1000000)⟩⟩, ⟨.polynomial 127, [0, 14, 31, 1, 15, 17, 3], ⟨149, false, (334543/1000000)⟩⟩]
def state23 : List Endpoint := [⟨149, false, (334543/1000000)⟩, ⟨479, false, (281621/1000000)⟩, ⟨369, true, (127197/500000)⟩, ⟨145, true, (275297/1000000)⟩, ⟨367, true, (47401/250000)⟩, ⟨136, true, (10973/31250)⟩, ⟨369, false, (131409/500000)⟩, ⟨369, true, (235089/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 128, [24, 4, 23, 22, 36, 19, 27], ⟨347, true, (462303/1000000)⟩⟩, ⟨.polynomial 129, [1, 27, 32, 0, 34, 20, 18], ⟨145, false, (121967/500000)⟩⟩]
def state24 : List Endpoint := [⟨145, false, (121967/500000)⟩, ⟨347, true, (462303/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS hCFP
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  exact false_of_endpoints (index := areaIndex (4,5,1))
    (l := 5) (u := 0) (low := (275297/1000000)) (high := (121967/500000))
    hstate24 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRppmpmmppmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmppmmm
