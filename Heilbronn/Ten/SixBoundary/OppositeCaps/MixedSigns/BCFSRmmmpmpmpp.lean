module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpmpmp

/-! The scalar contradiction of the BC/FS route Rmmmpmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpmpmpp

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-20969103913/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5744513273/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-8067724727/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-46206791753/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-122203965883/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((32380203179/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-29730986923/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-86546960337/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4349785461/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-9910038591/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((58642656077/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (34199969/50000000)⟩, ⟨569, false, (289689266541/500000000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨345, false, (6506672797/12500000000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨127, false, (152981746300461/251000000000000)⟩, ⟨259, false, (370631/500000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨234, false, (302564246219/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨15, false, (162077404491/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨34, false, (191252545579/250000000000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (136919034293/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (73520263449/500000000000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (1965803897/6250000000)⟩, ⟨249, true, (33643498821/100000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (313803267129/1000000000000)⟩, ⟨27, true, (4660048449/50000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (34199969/50000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((34199969/50000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (289689266541/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((289689266541/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (101928118297/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((101928118297/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (127204028903/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((127204028903/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (217592576647/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((217592576647/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (131235210881/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((131235210881/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (370631/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((370631/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (216351/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((216351/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (6506672797/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((6506672797/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (412920853623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((412920853623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (152981746300461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((152981746300461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (370631/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((370631/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437929/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437929/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (27103654023/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((27103654023/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (324132005371/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((324132005371/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (370631/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((370631/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (302564246219/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((302564246219/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (218650750669/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((218650750669/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (749141/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((749141/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (407137906693/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((407137906693/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109325649053/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109325649053/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (123623129091/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((123623129091/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (162077404491/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((162077404491/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (138191/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((138191/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2049095667/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2049095667/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (162077404491/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((162077404491/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (216351/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((216351/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (191252545579/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((191252545579/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (314642661/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((314642661/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (136919034293/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-136919034293/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (5920412627/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-5920412627/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (73520263449/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-73520263449/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (118764789119/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-118764789119/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (33649/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-33649/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (1965803897/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-1965803897/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (33643498821/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-33643498821/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (259264254913/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-259264254913/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (313803267129/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-313803267129/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (4660048449/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-4660048449/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [[(-1,[457, 139]), (-1,[579, 134]), (-1,[479, 135]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (-1,[57, 249]), (1,[27, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 9 0 5 6 7
def clause : Clause := [[(-1,[56, 479]), (-1,[567, 49]), (1,[67, 459]), (-1,[57, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [[(-1,[156, 479]), (1,[167, 459]), (-1,[567, 149]), (-1,[157, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (-1,[479, 135]), (1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(1,[47, 589]), (-1,[479, 58]), (-1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.supportPent (7,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C84

namespace C85
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C85

namespace C86
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,0,1,6,7⟩
def clause : Clause := [[(-1,[15, 567]), (1,[56, 157]), (-1,[57, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (-1,[78, 179]), (1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(-1,[478, 59]), (1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (-1,[156, 28]), (1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (-1,[569, 28]), (1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (1,[137, 49]), (-1,[347, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(1,[147, 259]), (-1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 4 9 0 5 1 8
def clause : Clause := [[(-1,[15, 489]), (1,[158, 49]), (-1,[18, 459]), (-1,[58, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 6 8 0 5 1 9
def clause : Clause := [[(1,[15, 689]), (-1,[159, 68]), (-1,[19, 568]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨5,0,6,7,9⟩
def clause : Clause := [[(1,[56, 579]), (-1,[57, 569]), (-1,[59, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (-1,[256, 136]), (1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [[(1,[346, 678]), (-1,[367, 468]), (-1,[368, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(1,[356, 168]), (-1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(1,[47, 789]), (-1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨8,4,1,6,7⟩
def clause : Clause := [[(1,[148, 678]), (-1,[468, 178]), (-1,[478, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 3 1 0 4 7 9
def clause : Clause := [[(-1,[47, 139]), (-1,[479, 13]), (-1,[79, 134]), (1,[49, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 4 9 0 1 7 8
def clause : Clause := [[(-1,[17, 489]), (1,[178, 49]), (-1,[78, 149]), (-1,[18, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 4 9 5 1 7 8
def clause : Clause := [[(-1,[157, 489]), (1,[178, 459]), (-1,[578, 149]), (-1,[158, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 6 8 0 4 1 7
def clause : Clause := [[(1,[14, 678]), (-1,[147, 68]), (-1,[17, 468]), (-1,[47, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(-1,[15]), (1,[17]), (-1,[57]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C155

namespace C156
def rel : Relation := Relation.supportPent (7,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C156

namespace C157
def rel : Relation := Relation.supportPent (8,1,9,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C157

namespace C158
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(1,[13, 367]), (-1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (-1,[137, 368]), (1,[138, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [[(1,[356, 689]), (-1,[368, 569]), (-1,[369, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨6,3,1,7,8⟩
def clause : Clause := [[(-1,[136, 678]), (1,[367, 168]), (-1,[368, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨6,3,7,8,9⟩
def clause : Clause := [[(1,[367, 689]), (-1,[368, 679]), (-1,[369, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(1,[37, 678]), (-1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (-1,[17, 479]), (1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(-1,[457, 179]), (1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [[(1,[457, 789]), (-1,[478, 579]), (-1,[479, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨7,5,1,8,9⟩
def clause : Clause := [[(-1,[157, 789]), (-1,[578, 179]), (1,[579, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (-1,[18, 578]), (1,[78, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (-1,[78, 689]), (1,[89, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨8,2,3,4,7⟩
def clause : Clause := [[(-1,[238, 478]), (1,[248, 378]), (-1,[278, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨8,3,5,6,7⟩
def clause : Clause := [[(-1,[358, 678]), (-1,[368, 578]), (1,[378, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨8,3,1,6,7⟩
def clause : Clause := [[(1,[138, 678]), (-1,[368, 178]), (-1,[378, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨8,4,6,7,9⟩
def clause : Clause := [[(-1,[468, 789]), (-1,[478, 689]), (1,[489, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨8,5,6,7,9⟩
def clause : Clause := [[(-1,[568, 789]), (-1,[578, 689]), (1,[589, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.plucker ⟨9,4,5,7,8⟩
def clause : Clause := [[(1,[459, 789]), (-1,[479, 589]), (-1,[489, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 2 4 1 6 7 8
def clause : Clause := [[(-1,[167, 248]), (1,[678, 124]), (-1,[178, 246]), (-1,[168, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 3 4 5 6 7 8
def clause : Clause := [[(-1,[567, 348]), (-1,[678, 345]), (-1,[578, 346]), (1,[568, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (1,[678, 134]), (-1,[178, 346]), (-1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(-1,[167, 358]), (1,[678, 135]), (-1,[178, 356]), (-1,[168, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 3 1 5 6 7 8
def clause : Clause := [[(-1,[567, 138]), (1,[678, 135]), (-1,[578, 136]), (-1,[568, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C83.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C83.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C84.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C84.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C85.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C85.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C86.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,1,9,7,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel false (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel false (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel false (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel false (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel false (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel false (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel false (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel true (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel true (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [28, 35], ⟨367, false, (132777/500000)⟩⟩, ⟨.polynomial 1, [88, 78, 62], ⟨25, true, (349/1250)⟩⟩, ⟨.polynomial 2, [30, 85, 80], ⟨356, false, (123351/250000)⟩⟩, ⟨.polynomial 3, [25, 80, 38], ⟨67, false, (308493/1000000)⟩⟩, ⟨.polynomial 4, [25, 82, 76], ⟨568, false, (251303/500000)⟩⟩, ⟨.polynomial 5, [71, 67, 50], ⟨245, true, (322919/1000000)⟩⟩, ⟨.polynomial 6, [91, 79, 90, 81, 32], ⟨15, true, (110401/1000000)⟩⟩, ⟨.polynomial 7, [92, 79, 89, 85, 28], ⟨36, true, (51731/500000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (51731/500000)⟩, ⟨15, true, (110401/1000000)⟩, ⟨245, true, (322919/1000000)⟩, ⟨568, false, (251303/500000)⟩, ⟨67, false, (308493/1000000)⟩, ⟨356, false, (123351/250000)⟩, ⟨25, true, (349/1250)⟩, ⟨367, false, (132777/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 70, 74, 71, 22], ⟨126, true, (112281/1000000)⟩⟩, ⟨.polynomial 9, [98, 61, 94, 77, 25], ⟨38, true, (49369/500000)⟩⟩, ⟨.polynomial 10, [95, 64, 0, 67, 39], ⟨358, true, (101739/1000000)⟩⟩, ⟨.polynomial 11, [97, 62, 3, 67, 38], ⟨346, true, (30207/250000)⟩⟩, ⟨.polynomial 12, [97, 63, 4, 65, 39], ⟨356, true, (8757/50000)⟩⟩, ⟨.polynomial 13, [83, 67, 81, 69, 30], ⟨138, true, (7243/62500)⟩⟩, ⟨.polynomial 14, [70, 57, 68, 60, 22], ⟨148, true, (67361/500000)⟩⟩, ⟨.polynomial 15, [72, 55, 71, 57, 20], ⟨349, true, (276333/1000000)⟩⟩]
def state1 : List Endpoint := [⟨349, true, (276333/1000000)⟩, ⟨148, true, (67361/500000)⟩, ⟨138, true, (7243/62500)⟩, ⟨356, true, (8757/50000)⟩, ⟨346, true, (30207/250000)⟩, ⟨358, true, (101739/1000000)⟩, ⟨38, true, (49369/500000)⟩, ⟨126, true, (112281/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [101, 58, 91, 73, 41], ⟨359, true, (149379/500000)⟩⟩, ⟨.polynomial 17, [102, 53, 10, 0, 24], ⟨59, true, (112693/1000000)⟩⟩, ⟨.polynomial 18, [103, 53, 95, 5, 40], ⟨357, true, (8173/50000)⟩⟩, ⟨.polynomial 19, [97, 8, 95, 6, 47], ⟨568, true, (173251/1000000)⟩⟩, ⟨.polynomial 20, [96, 62, 2, 63, 20], ⟨45, true, (298401/1000000)⟩⟩, ⟨.polynomial 20, [97, 63, 3, 64, 46], ⟨589, true, (147903/500000)⟩⟩, ⟨.polynomial 21, [15, 0, 98, 58, 24], ⟨59, true, (149/1250)⟩⟩, ⟨.polynomial 22, [100, 3, 99, 58, 45], ⟨578, true, (32621/200000)⟩⟩]
def state2 : List Endpoint := [⟨578, true, (32621/200000)⟩, ⟨59, true, (149/1250)⟩, ⟨589, true, (147903/500000)⟩, ⟨45, true, (298401/1000000)⟩, ⟨568, true, (173251/1000000)⟩, ⟨357, true, (8173/50000)⟩, ⟨59, true, (112693/1000000)⟩, ⟨359, true, (149379/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [108, 60, 97, 77, 47], ⟨139, true, (21593/200000)⟩⟩, ⟨.polynomial 24, [92, 57, 84, 66, 35], ⟨149, true, (93311/1000000)⟩⟩, ⟨.polynomial 25, [18, 60, 104, 74, 23], ⟨69, true, (111091/1000000)⟩⟩, ⟨.polynomial 26, [17, 70, 103, 81, 51], ⟨358, true, (106699/1000000)⟩⟩, ⟨.polynomial 27, [90, 109, 62, 117, 88, 20, 56], ⟨269, true, (2333/25000)⟩⟩, ⟨.polynomial 28, [85, 107, 80, 8, 17, 22, 57], ⟨146, true, (200637/1000000)⟩⟩, ⟨.polynomial 29, [86, 107, 71, 115, 85, 23, 55], ⟨137, true, (36219/200000)⟩⟩, ⟨.polynomial 30, [82, 107, 80, 24, 17, 109, 59], ⟨168, true, (24761/200000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (24761/200000)⟩, ⟨137, true, (36219/200000)⟩, ⟨146, true, (200637/1000000)⟩, ⟨269, true, (2333/25000)⟩, ⟨358, true, (106699/1000000)⟩, ⟨69, true, (111091/1000000)⟩, ⟨149, true, (93311/1000000)⟩, ⟨139, true, (21593/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [85, 104, 70, 22, 83, 108, 51], ⟨356, true, (7269/40000)⟩⟩, ⟨.polynomial 32, [117, 95, 84, 31, 25, 96, 49], ⟨16, true, (113933/1000000)⟩⟩, ⟨.polynomial 33, [78, 93, 67, 101, 73, 97, 38], ⟨127, true, (1979/10000)⟩⟩, ⟨.polynomial 34, [67, 92, 74, 88, 9, 16, 41], ⟨147, true, (48443/500000)⟩⟩, ⟨.polynomial 35, [15, 11, 78, 120, 13, 92, 43], ⟨49, true, (192609/1000000)⟩⟩, ⟨.polynomial 36, [117, 23, 109, 93, 116, 88, 64], ⟨468, true, (124793/1000000)⟩⟩, ⟨.polynomial 37, [116, 24, 110, 91, 114, 89, 33], ⟨13, true, (280383/1000000)⟩⟩, ⟨.polynomial 38, [33, 90, 101, 95, 105, 92, 54], ⟨456, true, (7297/40000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (7297/40000)⟩, ⟨13, true, (280383/1000000)⟩, ⟨468, true, (124793/1000000)⟩, ⟨49, true, (192609/1000000)⟩, ⟨147, true, (48443/500000)⟩, ⟨127, true, (1979/10000)⟩, ⟨16, true, (113933/1000000)⟩, ⟨356, true, (7269/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [106, 9, 98, 96, 105, 91, 55], ⟨467, true, (134157/1000000)⟩⟩, ⟨.polynomial 40, [1, 16, 75, 97, 83, 92, 48], ⟨469, true, (25737/125000)⟩⟩, ⟨.polynomial 41, [86, 17, 75, 98, 81, 95, 46], ⟨137, true, (225809/1000000)⟩⟩, ⟨.polynomial 42, [41, 82, 104, 6, 120, 107, 47], ⟨27, true, (172723/1000000)⟩⟩, ⟨.polynomial 43, [129, 18, 37, 28, 5, 86, 51], ⟨49, true, (8019/40000)⟩⟩, ⟨.polynomial 44, [123, 84, 80, 0, 122, 3, 49], ⟨67, true, (29293/200000)⟩⟩, ⟨.polynomial 45, [84, 85, 81, 20, 83, 4, 50], ⟨167, true, (30891/250000)⟩⟩, ⟨.polynomial 46, [102, 83, 86, 100, 31, 84, 52], ⟨379, true, (39729/250000)⟩⟩]
def state5 : List Endpoint := [⟨379, true, (39729/250000)⟩, ⟨167, true, (30891/250000)⟩, ⟨67, true, (29293/200000)⟩, ⟨49, true, (8019/40000)⟩, ⟨27, true, (172723/1000000)⟩, ⟨137, true, (225809/1000000)⟩, ⟨469, true, (25737/125000)⟩, ⟨467, true, (134157/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨379, true, (39729/250000)⟩, ⟨167, true, (30891/250000)⟩, ⟨67, true, (29293/200000)⟩, ⟨49, true, (8019/40000)⟩, ⟨27, true, (172723/1000000)⟩, ⟨137, true, (225809/1000000)⟩, ⟨469, true, (25737/125000)⟩, ⟨467, true, (134157/1000000)⟩, ⟨456, true, (7297/40000)⟩, ⟨13, true, (280383/1000000)⟩, ⟨468, true, (124793/1000000)⟩, ⟨147, true, (48443/500000)⟩, ⟨127, true, (1979/10000)⟩, ⟨16, true, (113933/1000000)⟩, ⟨356, true, (7269/40000)⟩, ⟨168, true, (24761/200000)⟩, ⟨146, true, (200637/1000000)⟩, ⟨269, true, (2333/25000)⟩, ⟨358, true, (106699/1000000)⟩, ⟨69, true, (111091/1000000)⟩, ⟨139, true, (21593/200000)⟩, ⟨578, true, (32621/200000)⟩, ⟨357, true, (8173/50000)⟩, ⟨148, true, (67361/500000)⟩, ⟨138, true, (7243/62500)⟩, ⟨346, true, (30207/250000)⟩, ⟨38, true, (49369/500000)⟩, ⟨126, true, (112281/1000000)⟩, ⟨36, true, (51731/500000)⟩, ⟨15, true, (110401/1000000)⟩, ⟨245, true, (322919/1000000)⟩, ⟨67, false, (308493/1000000)⟩, ⟨367, false, (132777/500000)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨569, false, (289689266541/500000000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨259, false, (370631/500000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨15, false, (162077404491/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (1965803897/6250000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 29, 33, 34, 36, 38, 39, 40, 41, 42, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 91, 92, 95, 96, 98, 99, 101, 102, 104, 105, 106, 107, 109, 110, 111, 114, 115, 116, 117, 119, 120, 121, 122, 124, 125, 127, 128, 133, 136, 137] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [68, 92, 88, 69, 3, 21, 33], ⟨47, true, (154809/1000000)⟩⟩, ⟨.polynomial 48, [70, 92, 93, 12, 95, 67, 56], ⟨178, true, (73793/500000)⟩⟩, ⟨.polynomial 49, [20, 21, 94, 74, 28, 65, 60], ⟨689, true, (120109/1000000)⟩⟩, ⟨.polynomial 50, [99, 64, 32, 3, 12, 65, 43], ⟨79, true, (15623/125000)⟩⟩, ⟨.polynomial 51, [73, 0, 96, 72, 98, 66, 59], ⟨789, true, (147989/1000000)⟩⟩, ⟨.polynomial 52, [35, 66, 88, 73, 90, 67, 43], ⟨279, true, (40959/200000)⟩⟩, ⟨.polynomial 53, [84, 67, 81, 74, 83, 68, 44], ⟨379, true, (95959/500000)⟩⟩, ⟨.polynomial 54, [74, 75, 23, 69, 15, 68, 45], ⟨679, true, (29323/250000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (29323/250000)⟩, ⟨379, true, (95959/500000)⟩, ⟨279, true, (40959/200000)⟩, ⟨789, true, (147989/1000000)⟩, ⟨79, true, (15623/125000)⟩, ⟨689, true, (120109/1000000)⟩, ⟨178, true, (73793/500000)⟩, ⟨47, true, (154809/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [12, 101, 89], ⟨25, true, (358723/1000000)⟩⟩, ⟨.polynomial 56, [37, 104, 34], ⟨34, true, (31729/100000)⟩⟩, ⟨.polynomial 57, [38, 23, 84], ⟨13, true, (62079/200000)⟩⟩, ⟨.polynomial 58, [39, 13, 84], ⟨37, true, (342927/1000000)⟩⟩, ⟨.polynomial 59, [40, 31, 84], ⟨39, true, (307553/1000000)⟩⟩, ⟨.polynomial 60, [12, 106, 83], ⟨45, true, (340809/1000000)⟩⟩, ⟨.polynomial 61, [109, 103, 24], ⟨48, true, (310793/1000000)⟩⟩, ⟨.polynomial 62, [108, 17, 79], ⟨56, true, (66493/200000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (66493/200000)⟩, ⟨48, true, (310793/1000000)⟩, ⟨45, true, (340809/1000000)⟩, ⟨39, true, (307553/1000000)⟩, ⟨37, true, (342927/1000000)⟩, ⟨13, true, (62079/200000)⟩, ⟨34, true, (31729/100000)⟩, ⟨25, true, (358723/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [109, 67, 37], ⟨78, false, (618501/1000000)⟩⟩, ⟨.polynomial 64, [30, 106, 32], ⟨18, true, (165369/500000)⟩⟩, ⟨.polynomial 65, [107, 37, 15], ⟨89, true, (1621/5000)⟩⟩, ⟨.polynomial 66, [106, 101, 33], ⟨235, true, (14709/40000)⟩⟩, ⟨.polynomial 67, [104, 102, 28], ⟨245, true, (14737/40000)⟩⟩, ⟨.polynomial 68, [105, 100, 28], ⟨247, true, (320157/1000000)⟩⟩, ⟨.polynomial 69, [106, 39, 28], ⟨249, true, (49027/125000)⟩⟩, ⟨.polynomial 70, [104, 35, 89], ⟨125, true, (3839/10000)⟩⟩]
def state8 : List Endpoint := [⟨125, true, (3839/10000)⟩, ⟨249, true, (49027/125000)⟩, ⟨247, true, (320157/1000000)⟩, ⟨245, true, (14737/40000)⟩, ⟨235, true, (14709/40000)⟩, ⟨89, true, (1621/5000)⟩, ⟨18, true, (165369/500000)⟩, ⟨78, false, (618501/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [105, 18, 86], ⟨259, true, (78159/200000)⟩⟩, ⟨.polynomial 72, [47, 30, 91], ⟨135, true, (482269/1000000)⟩⟩, ⟨.polynomial 73, [96, 37, 92], ⟨145, true, (141443/500000)⟩⟩, ⟨.polynomial 74, [93, 91, 28], ⟨156, true, (77391/250000)⟩⟩, ⟨.polynomial 75, [94, 49, 26], ⟨158, true, (403691/1000000)⟩⟩, ⟨.polynomial 76, [93, 91, 21], ⟨569, true, (75823/250000)⟩⟩, ⟨.polynomial 77, [51, 92, 25], ⟨589, true, (202047/500000)⟩⟩, ⟨.polynomial 78, [22, 73], ⟨29, true, (98793/1000000)⟩⟩]
def state9 : List Endpoint := [⟨29, true, (98793/1000000)⟩, ⟨589, true, (202047/500000)⟩, ⟨569, true, (75823/250000)⟩, ⟨158, true, (403691/1000000)⟩, ⟨156, true, (77391/250000)⟩, ⟨145, true, (141443/500000)⟩, ⟨135, true, (482269/1000000)⟩, ⟨259, true, (78159/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 79, [2, 84], ⟨59, true, (9793/62500)⟩⟩, ⟨.polynomial 80, [17, 67], ⟨69, true, (36043/250000)⟩⟩, ⟨.polynomial 81, [16, 17], ⟨17, true, (5231/40000)⟩⟩, ⟨.polynomial 82, [28, 67], ⟨679, true, (142099/1000000)⟩⟩, ⟨.polynomial 83, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 84, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 85, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [98, 120, 132, 43, 25, 18], ⟨457, true, (20963/200000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (20963/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨679, true, (142099/1000000)⟩, ⟨17, true, (5231/40000)⟩, ⟨69, true, (36043/250000)⟩, ⟨59, true, (9793/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨457, true, (20963/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨679, true, (142099/1000000)⟩, ⟨17, true, (5231/40000)⟩, ⟨69, true, (36043/250000)⟩, ⟨59, true, (9793/62500)⟩, ⟨29, true, (98793/1000000)⟩, ⟨589, true, (202047/500000)⟩, ⟨158, true, (403691/1000000)⟩, ⟨156, true, (77391/250000)⟩, ⟨145, true, (141443/500000)⟩, ⟨135, true, (482269/1000000)⟩, ⟨259, true, (78159/200000)⟩, ⟨125, true, (3839/10000)⟩, ⟨249, true, (49027/125000)⟩, ⟨247, true, (320157/1000000)⟩, ⟨245, true, (14737/40000)⟩, ⟨235, true, (14709/40000)⟩, ⟨89, true, (1621/5000)⟩, ⟨18, true, (165369/500000)⟩, ⟨56, true, (66493/200000)⟩, ⟨48, true, (310793/1000000)⟩, ⟨39, true, (307553/1000000)⟩, ⟨37, true, (342927/1000000)⟩, ⟨13, true, (62079/200000)⟩, ⟨34, true, (31729/100000)⟩, ⟨25, true, (358723/1000000)⟩, ⟨379, true, (95959/500000)⟩, ⟨789, true, (147989/1000000)⟩, ⟨47, true, (154809/1000000)⟩, ⟨67, true, (29293/200000)⟩, ⟨469, true, (25737/125000)⟩, ⟨147, true, (48443/500000)⟩, ⟨356, true, (7269/40000)⟩, ⟨168, true, (24761/200000)⟩, ⟨146, true, (200637/1000000)⟩, ⟨358, true, (106699/1000000)⟩, ⟨139, true, (21593/200000)⟩, ⟨357, true, (8173/50000)⟩, ⟨148, true, (67361/500000)⟩, ⟨138, true, (7243/62500)⟩, ⟨38, true, (49369/500000)⟩, ⟨126, true, (112281/1000000)⟩, ⟨36, true, (51731/500000)⟩, ⟨15, true, (110401/1000000)⟩, ⟨67, false, (308493/1000000)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨259, false, (370631/500000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨15, false, (162077404491/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 33, 35, 39, 42, 46, 51, 54, 55, 56, 58, 60, 62, 63, 64, 66, 67, 68, 69, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 108, 109, 111, 112, 114, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 129, 130, 132, 133, 135, 136, 137, 138] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [72, 35, 22, 45, 26, 46], ⟨16, true, (33111/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [73, 36, 23, 46, 73], ⟨356, false, (429477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 37, 24, 47, 25, 86, 82], ⟨468, true, (69367/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 38, 25, 48, 98, 42, 80], ⟨169, true, (98749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 44, 101, 29, 99, 43, 81], ⟨179, true, (5913/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [76, 88, 4, 50, 32, 90], ⟨346, true, (7583/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [77, 89, 5, 51, 102, 44, 16], ⟨568, true, (238343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 90, 6, 52, 27, 88, 81], ⟨689, true, (25233/200000)⟩⟩]
def state11 : List Endpoint := [⟨689, true, (25233/200000)⟩, ⟨568, true, (238343/1000000)⟩, ⟨346, true, (7583/62500)⟩, ⟨179, true, (5913/62500)⟩, ⟨169, true, (98749/1000000)⟩, ⟨468, true, (69367/500000)⟩, ⟨356, false, (429477/1000000)⟩, ⟨16, true, (33111/250000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,1, false⟩, [74, 84, 40, 105, 75, 72], ⟨17, false, (7516/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [75, 85, 41, 106, 36, 95, 3], ⟨347, true, (2533/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [76, 86, 42, 107, 109, 45], ⟨357, true, (164699/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [77, 87, 43, 108, 37, 65, 94], ⟨137, false, (232011/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [78, 88, 44, 109, 57, 10], ⟨367, false, (124237/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,9, false⟩, [79, 89, 45, 110, 37, 66, 95], ⟨379, false, (387109/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [80, 90, 46, 111, 37, 94, 11], ⟨478, true, (142561/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [81, 91, 47, 112, 111, 8], ⟨578, true, (175347/1000000)⟩⟩]
def state12 : List Endpoint := [⟨578, true, (175347/1000000)⟩, ⟨478, true, (142561/1000000)⟩, ⟨379, false, (387109/1000000)⟩, ⟨367, false, (124237/500000)⟩, ⟨137, false, (232011/500000)⟩, ⟨357, true, (164699/1000000)⟩, ⟨347, true, (2533/15625)⟩, ⟨17, false, (7516/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [82, 92, 48, 113, 37, 65, 52], ⟨178, false, (211611/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [82, 10, 111, 39, 116, 60], ⟨36, true, (111329/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [83, 11, 112, 40, 64, 39], ⟨16, true, (137463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 12, 113, 41, 120, 38, 112], ⟨236, true, (30553/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [85, 13, 114, 42, 92, 58], ⟨356, false, (25241/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [86, 14, 115, 43, 83, 30], ⟨689, false, (406171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,2, true⟩, [82, 105, 66, 2, 25, 23], ⟨26, false, (213279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [83, 106, 67, 3, 41, 109, 35], ⟨456, true, (196097/1000000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (196097/1000000)⟩, ⟨26, false, (213279/1000000)⟩, ⟨689, false, (406171/1000000)⟩, ⟨356, false, (25241/62500)⟩, ⟨236, true, (30553/250000)⟩, ⟨16, true, (137463/1000000)⟩, ⟨36, true, (111329/1000000)⟩, ⟨178, false, (211611/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [84, 107, 68, 4, 41, 14, 58], ⟨467, true, (140213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [84, 1, 115, 116, 117, 40], ⟨126, true, (121631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [85, 2, 116, 117, 42, 40], ⟨269, true, (1649/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 64, 1, 118, 120, 111, 69], ⟨368, true, (47727/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [79, 103, 107, 28, 128, 56, 36], ⟨27, true, (192851/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [80, 104, 108, 29, 56, 128, 53], ⟨37, true, (196109/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [81, 105, 109, 30, 128, 52, 36], ⟨67, true, (156499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [82, 106, 110, 31, 123, 46, 119], ⟨127, true, (123051/500000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (123051/500000)⟩, ⟨67, true, (156499/1000000)⟩, ⟨37, true, (196109/500000)⟩, ⟨27, true, (192851/1000000)⟩, ⟨368, true, (47727/500000)⟩, ⟨269, true, (1649/15625)⟩, ⟨126, true, (121631/1000000)⟩, ⟨467, true, (140213/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨127, true, (123051/500000)⟩, ⟨67, true, (156499/1000000)⟩, ⟨37, true, (196109/500000)⟩, ⟨27, true, (192851/1000000)⟩, ⟨368, true, (47727/500000)⟩, ⟨269, true, (1649/15625)⟩, ⟨467, true, (140213/1000000)⟩, ⟨456, true, (196097/1000000)⟩, ⟨26, false, (213279/1000000)⟩, ⟨689, false, (406171/1000000)⟩, ⟨356, false, (25241/62500)⟩, ⟨236, true, (30553/250000)⟩, ⟨16, true, (137463/1000000)⟩, ⟨36, true, (111329/1000000)⟩, ⟨178, false, (211611/500000)⟩, ⟨578, true, (175347/1000000)⟩, ⟨478, true, (142561/1000000)⟩, ⟨379, false, (387109/1000000)⟩, ⟨367, false, (124237/500000)⟩, ⟨137, false, (232011/500000)⟩, ⟨357, true, (164699/1000000)⟩, ⟨17, false, (7516/15625)⟩, ⟨689, true, (25233/200000)⟩, ⟨568, true, (238343/1000000)⟩, ⟨346, true, (7583/62500)⟩, ⟨179, true, (5913/62500)⟩, ⟨169, true, (98749/1000000)⟩, ⟨468, true, (69367/500000)⟩, ⟨457, true, (20963/200000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨679, true, (142099/1000000)⟩, ⟨17, true, (5231/40000)⟩, ⟨69, true, (36043/250000)⟩, ⟨59, true, (9793/62500)⟩, ⟨158, true, (403691/1000000)⟩, ⟨156, true, (77391/250000)⟩, ⟨135, true, (482269/1000000)⟩, ⟨259, true, (78159/200000)⟩, ⟨379, true, (95959/500000)⟩, ⟨789, true, (147989/1000000)⟩, ⟨47, true, (154809/1000000)⟩, ⟨469, true, (25737/125000)⟩, ⟨147, true, (48443/500000)⟩, ⟨356, true, (7269/40000)⟩, ⟨168, true, (24761/200000)⟩, ⟨146, true, (200637/1000000)⟩, ⟨358, true, (106699/1000000)⟩, ⟨139, true, (21593/200000)⟩, ⟨148, true, (67361/500000)⟩, ⟨38, true, (49369/500000)⟩, ⟨67, false, (308493/1000000)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨259, false, (370631/500000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨15, false, (162077404491/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 133] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [55, 78, 82, 28, 87, 37, 48], ⟨137, true, (266403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [56, 79, 83, 29, 25, 45, 85], ⟨367, true, (59007/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [57, 80, 84, 30, 48, 38, 28], ⟨167, true, (82787/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [58, 81, 85, 31, 52, 38, 80], ⟨178, true, (168311/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [59, 82, 86, 32, 31, 27, 26], ⟨678, true, (152823/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [59, 2, 84, 86, 93, 92, 29], ⟨347, true, (35301/200000)⟩⟩, ⟨.polynomial 0, [4, 85], ⟨35, true, (89733/125000)⟩⟩, ⟨.polynomial 86, [86, 2], ⟨58, true, (752673/1000000)⟩⟩]
def state15 : List Endpoint := [⟨58, true, (752673/1000000)⟩, ⟨35, true, (89733/125000)⟩, ⟨347, true, (35301/200000)⟩, ⟨678, true, (152823/1000000)⟩, ⟨178, true, (168311/1000000)⟩, ⟨167, true, (82787/500000)⟩, ⟨367, true, (59007/500000)⟩, ⟨137, true, (266403/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 1, [11, 106, 99], ⟨25, true, (378851/1000000)⟩⟩, ⟨.polynomial 87, [22, 108, 33], ⟨34, true, (325657/1000000)⟩⟩, ⟨.polynomial 88, [23, 22, 95], ⟨13, true, (10681/31250)⟩⟩, ⟨.polynomial 89, [24, 44, 95], ⟨39, true, (348501/1000000)⟩⟩, ⟨.polynomial 90, [53, 110, 40], ⟨45, true, (22039/62500)⟩⟩, ⟨.polynomial 91, [112, 109, 40], ⟨48, true, (162367/500000)⟩⟩, ⟨.polynomial 3, [112, 15, 93], ⟨56, true, (342499/1000000)⟩⟩, ⟨.polynomial 4, [83, 0, 111], ⟨568, false, (439107/1000000)⟩⟩]
def state16 : List Endpoint := [⟨568, false, (439107/1000000)⟩, ⟨56, true, (342499/1000000)⟩, ⟨48, true, (162367/500000)⟩, ⟨45, true, (22039/62500)⟩, ⟨39, true, (348501/1000000)⟩, ⟨13, true, (10681/31250)⟩, ⟨34, true, (325657/1000000)⟩, ⟨25, true, (378851/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [28, 112, 61], ⟨18, true, (88567/250000)⟩⟩, ⟨.polynomial 93, [18, 113, 12], ⟨78, true, (201161/500000)⟩⟩, ⟨.polynomial 94, [114, 51, 40], ⟨89, true, (363337/1000000)⟩⟩, ⟨.polynomial 95, [30, 111, 63], ⟨235, true, (396937/1000000)⟩⟩, ⟨.polynomial 96, [31, 109, 18], ⟨237, true, (166613/500000)⟩⟩, ⟨.polynomial 5, [114, 113, 28], ⟨245, true, (382097/1000000)⟩⟩, ⟨.polynomial 97, [115, 111, 28], ⟨247, true, (326213/1000000)⟩⟩, ⟨.polynomial 98, [116, 28, 65], ⟨249, true, (25277/62500)⟩⟩]
def state17 : List Endpoint := [⟨249, true, (25277/62500)⟩, ⟨247, true, (326213/1000000)⟩, ⟨245, true, (382097/1000000)⟩, ⟨237, true, (166613/500000)⟩, ⟨235, true, (396937/1000000)⟩, ⟨89, true, (363337/1000000)⟩, ⟨78, true, (201161/500000)⟩, ⟨18, true, (88567/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 99, [115, 24, 105], ⟨125, true, (216051/500000)⟩⟩, ⟨.polynomial 100, [45, 24, 106], ⟨135, true, (262051/500000)⟩⟩, ⟨.polynomial 101, [46, 65, 104], ⟨359, true, (449617/1000000)⟩⟩, ⟨.polynomial 102, [55, 109, 105], ⟨459, true, (58163/200000)⟩⟩, ⟨.polynomial 103, [109, 107, 25], ⟨156, true, (175787/500000)⟩⟩, ⟨.polynomial 104, [110, 44, 25], ⟨158, true, (218329/500000)⟩⟩, ⟨.polynomial 105, [109, 108, 61], ⟨569, true, (328099/1000000)⟩⟩, ⟨.polynomial 106, [46, 109, 71], ⟨589, true, (26021/62500)⟩⟩]
def state18 : List Endpoint := [⟨589, true, (26021/62500)⟩, ⟨569, true, (328099/1000000)⟩, ⟨158, true, (218329/500000)⟩, ⟨156, true, (175787/500000)⟩, ⟨459, true, (58163/200000)⟩, ⟨359, true, (449617/1000000)⟩, ⟨135, true, (262051/500000)⟩, ⟨125, true, (216051/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 107, [132, 24, 23, 82, 107], ⟨28, true, (12411/100000)⟩⟩, ⟨.polynomial 6, [26, 130, 22, 67, 106], ⟨15, true, (146791/1000000)⟩⟩, ⟨.polynomial 7, [27, 130, 84, 19, 102], ⟨36, true, (114999/1000000)⟩⟩, ⟨.polynomial 9, [135, 82, 28, 130, 99], ⟨38, true, (103451/1000000)⟩⟩, ⟨.polynomial 11, [26, 121, 1, 123, 110], ⟨346, true, (65491/500000)⟩⟩, ⟨.polynomial 12, [30, 122, 2, 11, 111], ⟨356, true, (24493/125000)⟩⟩, ⟨.polynomial 108, [12, 42, 85, 123, 48], ⟨138, true, (29689/200000)⟩⟩, ⟨.polynomial 109, [86, 123, 12, 43, 49], ⟨389, true, (3271/25000)⟩⟩]
def state19 : List Endpoint := [⟨389, true, (3271/25000)⟩, ⟨138, true, (29689/200000)⟩, ⟨356, true, (24493/125000)⟩, ⟨346, true, (65491/500000)⟩, ⟨38, true, (103451/1000000)⟩, ⟨36, true, (114999/1000000)⟩, ⟨15, true, (146791/1000000)⟩, ⟨28, true, (12411/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨389, true, (3271/25000)⟩, ⟨138, true, (29689/200000)⟩, ⟨356, true, (24493/125000)⟩, ⟨346, true, (65491/500000)⟩, ⟨38, true, (103451/1000000)⟩, ⟨36, true, (114999/1000000)⟩, ⟨15, true, (146791/1000000)⟩, ⟨28, true, (12411/100000)⟩, ⟨589, true, (26021/62500)⟩, ⟨569, true, (328099/1000000)⟩, ⟨158, true, (218329/500000)⟩, ⟨156, true, (175787/500000)⟩, ⟨459, true, (58163/200000)⟩, ⟨135, true, (262051/500000)⟩, ⟨125, true, (216051/500000)⟩, ⟨249, true, (25277/62500)⟩, ⟨247, true, (326213/1000000)⟩, ⟨245, true, (382097/1000000)⟩, ⟨237, true, (166613/500000)⟩, ⟨235, true, (396937/1000000)⟩, ⟨89, true, (363337/1000000)⟩, ⟨78, true, (201161/500000)⟩, ⟨18, true, (88567/250000)⟩, ⟨568, false, (439107/1000000)⟩, ⟨56, true, (342499/1000000)⟩, ⟨48, true, (162367/500000)⟩, ⟨45, true, (22039/62500)⟩, ⟨39, true, (348501/1000000)⟩, ⟨13, true, (10681/31250)⟩, ⟨25, true, (378851/1000000)⟩, ⟨58, true, (752673/1000000)⟩, ⟨35, true, (89733/125000)⟩, ⟨347, true, (35301/200000)⟩, ⟨678, true, (152823/1000000)⟩, ⟨167, true, (82787/500000)⟩, ⟨367, true, (59007/500000)⟩, ⟨137, true, (266403/1000000)⟩, ⟨127, true, (123051/500000)⟩, ⟨37, true, (196109/500000)⟩, ⟨368, true, (47727/500000)⟩, ⟨26, false, (213279/1000000)⟩, ⟨689, false, (406171/1000000)⟩, ⟨356, false, (25241/62500)⟩, ⟨178, false, (211611/500000)⟩, ⟨478, true, (142561/1000000)⟩, ⟨379, false, (387109/1000000)⟩, ⟨367, false, (124237/500000)⟩, ⟨137, false, (232011/500000)⟩, ⟨17, false, (7516/15625)⟩, ⟨568, true, (238343/1000000)⟩, ⟨179, true, (5913/62500)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨17, true, (5231/40000)⟩, ⟨259, true, (78159/200000)⟩, ⟨379, true, (95959/500000)⟩, ⟨789, true, (147989/1000000)⟩, ⟨147, true, (48443/500000)⟩, ⟨67, false, (308493/1000000)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨259, false, (370631/500000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨15, false, (162077404491/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 42, 44, 48, 49, 50, 54, 56, 57, 58, 59, 61, 63, 65, 69, 70, 72, 78, 79, 80, 83, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 110, [26, 95, 102, 17, 82], ⟨457, true, (108581/1000000)⟩⟩, ⟨.polynomial 18, [32, 85, 103, 3, 76], ⟨357, true, (171861/1000000)⟩⟩, ⟨.polynomial 111, [8, 86, 104, 13, 77], ⟨157, true, (2929/31250)⟩⟩, ⟨.polynomial 21, [9, 11, 33, 88, 63], ⟨59, true, (16079/100000)⟩⟩, ⟨.polynomial 22, [106, 53, 34, 88, 79], ⟨578, true, (186381/1000000)⟩⟩, ⟨.polynomial 23, [33, 90, 106, 18, 81], ⟨139, true, (31053/250000)⟩⟩, ⟨.polynomial 112, [28, 91, 107, 16, 82], ⟨189, true, (56729/500000)⟩⟩, ⟨.polynomial 113, [98, 57, 1, 64, 54], ⟨149, true, (122793/1000000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (122793/1000000)⟩, ⟨189, true, (56729/500000)⟩, ⟨139, true, (31053/250000)⟩, ⟨578, true, (186381/1000000)⟩, ⟨59, true, (16079/100000)⟩, ⟨157, true, (2929/31250)⟩, ⟨357, true, (171861/1000000)⟩, ⟨457, true, (108581/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 114, [13, 19, 32, 97, 50], ⟨16, true, (89491/500000)⟩⟩, ⟨.polynomial 115, [33, 48, 109, 11, 32], ⟨36, true, (7247/62500)⟩⟩, ⟨.polynomial 25, [0, 19, 34, 98, 52], ⟨69, true, (173071/1000000)⟩⟩, ⟨.polynomial 116, [64, 67, 32, 61, 54], ⟨79, true, (8479/62500)⟩⟩, ⟨.polynomial 117, [44, 62, 48, 98, 57], ⟨147, true, (53569/500000)⟩⟩, ⟨.polynomial 26, [17, 100, 43, 103, 90], ⟨358, true, (115231/1000000)⟩⟩, ⟨.polynomial 118, [39, 24, 36, 101, 88], ⟨148, true, (99899/500000)⟩⟩, ⟨.polynomial 119, [40, 23, 35, 102, 89], ⟨489, true, (193217/1000000)⟩⟩]
def state21 : List Endpoint := [⟨489, true, (193217/1000000)⟩, ⟨148, true, (99899/500000)⟩, ⟨358, true, (115231/1000000)⟩, ⟨147, true, (53569/500000)⟩, ⟨79, true, (8479/62500)⟩, ⟨69, true, (173071/1000000)⟩, ⟨36, true, (7247/62500)⟩, ⟨16, true, (89491/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 28, [107, 40, 105, 42, 19, 22, 97], ⟨146, true, (62031/250000)⟩⟩, ⟨.polynomial 30, [106, 47, 56, 23, 18, 41, 98], ⟨168, true, (77913/500000)⟩⟩, ⟨.polynomial 120, [57, 14, 18, 42, 106, 48, 99], ⟨689, true, (75201/500000)⟩⟩, ⟨.polynomial 121, [63, 15, 3, 121, 105, 49, 97], ⟨789, true, (16071/100000)⟩⟩, ⟨.polynomial 122, [34, 120, 31, 27, 116, 42, 94], ⟨126, true, (133507/1000000)⟩⟩, ⟨.polynomial 123, [117, 41, 30, 28, 75, 121, 95], ⟨269, true, (31687/250000)⟩⟩, ⟨.polynomial 124, [113, 122, 5, 26, 111, 47, 94], ⟨346, true, (8347/62500)⟩⟩, ⟨.polynomial 31, [36, 123, 34, 27, 112, 53, 95], ⟨356, true, (207051/1000000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (207051/1000000)⟩, ⟨346, true, (8347/62500)⟩, ⟨269, true, (31687/250000)⟩, ⟨126, true, (133507/1000000)⟩, ⟨789, true, (16071/100000)⟩, ⟨689, true, (75201/500000)⟩, ⟨168, true, (77913/500000)⟩, ⟨146, true, (62031/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [37, 124, 35, 28, 113, 54, 66], ⟨18, true, (192037/500000)⟩⟩, ⟨.polynomial 125, [116, 13, 12, 52, 57, 126, 72], ⟨49, true, (254731/1000000)⟩⟩, ⟨.polynomial 126, [76, 43, 112, 40, 18, 121, 93], ⟨147, true, (23677/200000)⟩⟩, ⟨.polynomial 37, [51, 28, 127, 40, 57, 116, 107], ⟨568, true, (32697/125000)⟩⟩, ⟨.polynomial 37, [52, 29, 128, 41, 58, 117, 51], ⟨13, true, (193099/500000)⟩⟩, ⟨.polynomial 38, [46, 118, 125, 120, 126, 42, 99], ⟨456, true, (39631/200000)⟩⟩, ⟨.polynomial 39, [127, 66, 123, 121, 46, 119, 100], ⟨467, true, (9573/62500)⟩⟩, ⟨.polynomial 40, [1, 25, 40, 122, 43, 120, 96], ⟨469, true, (239801/1000000)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (239801/1000000)⟩, ⟨467, true, (9573/62500)⟩, ⟨456, true, (39631/200000)⟩, ⟨13, true, (193099/500000)⟩, ⟨568, true, (32697/125000)⟩, ⟨147, true, (23677/200000)⟩, ⟨49, true, (254731/1000000)⟩, ⟨18, true, (192037/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 127, [38, 87, 117, 70, 133, 30, 79], ⟨59, true, (34753/200000)⟩⟩, ⟨.polynomial 42, [62, 119, 128, 7, 135, 48, 95], ⟨27, true, (8873/40000)⟩⟩, ⟨.polynomial 128, [40, 18, 9, 46, 64, 26, 94], ⟨49, true, (142551/500000)⟩⟩, ⟨.polynomial 44, [59, 121, 119, 0, 137, 3, 97], ⟨67, true, (37073/200000)⟩⟩, ⟨.polynomial 47, [122, 66, 24, 123, 1, 31, 95], ⟨47, true, (198469/1000000)⟩⟩, ⟨.polynomial 48, [124, 90, 67, 10, 62, 34, 115], ⟨178, true, (1527/8000)⟩⟩, ⟨.polynomial 129, [142, 10, 57, 138, 67, 77, 119], ⟨268, true, (112553/1000000)⟩⟩, ⟨.polynomial 130, [124, 139, 140, 11, 6, 21, 80], ⟨15, true, (2957/20000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (2957/20000)⟩, ⟨268, true, (112553/1000000)⟩, ⟨178, true, (1527/8000)⟩, ⟨47, true, (198469/1000000)⟩, ⟨67, true, (37073/200000)⟩, ⟨49, true, (142551/500000)⟩, ⟨27, true, (8873/40000)⟩, ⟨59, true, (34753/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨15, true, (2957/20000)⟩, ⟨268, true, (112553/1000000)⟩, ⟨178, true, (1527/8000)⟩, ⟨47, true, (198469/1000000)⟩, ⟨67, true, (37073/200000)⟩, ⟨27, true, (8873/40000)⟩, ⟨469, true, (239801/1000000)⟩, ⟨467, true, (9573/62500)⟩, ⟨456, true, (39631/200000)⟩, ⟨13, true, (193099/500000)⟩, ⟨147, true, (23677/200000)⟩, ⟨356, true, (207051/1000000)⟩, ⟨346, true, (8347/62500)⟩, ⟨269, true, (31687/250000)⟩, ⟨126, true, (133507/1000000)⟩, ⟨789, true, (16071/100000)⟩, ⟨689, true, (75201/500000)⟩, ⟨168, true, (77913/500000)⟩, ⟨146, true, (62031/250000)⟩, ⟨148, true, (99899/500000)⟩, ⟨358, true, (115231/1000000)⟩, ⟨69, true, (173071/1000000)⟩, ⟨36, true, (7247/62500)⟩, ⟨16, true, (89491/500000)⟩, ⟨149, true, (122793/1000000)⟩, ⟨189, true, (56729/500000)⟩, ⟨139, true, (31053/250000)⟩, ⟨578, true, (186381/1000000)⟩, ⟨157, true, (2929/31250)⟩, ⟨357, true, (171861/1000000)⟩, ⟨457, true, (108581/1000000)⟩, ⟨389, true, (3271/25000)⟩, ⟨138, true, (29689/200000)⟩, ⟨38, true, (103451/1000000)⟩, ⟨569, true, (328099/1000000)⟩, ⟨135, true, (262051/500000)⟩, ⟨237, true, (166613/500000)⟩, ⟨78, true, (201161/500000)⟩, ⟨48, true, (162367/500000)⟩, ⟨25, true, (378851/1000000)⟩, ⟨58, true, (752673/1000000)⟩, ⟨35, true, (89733/125000)⟩, ⟨678, true, (152823/1000000)⟩, ⟨167, true, (82787/500000)⟩, ⟨367, true, (59007/500000)⟩, ⟨137, true, (266403/1000000)⟩, ⟨127, true, (123051/500000)⟩, ⟨368, true, (47727/500000)⟩, ⟨26, false, (213279/1000000)⟩, ⟨178, false, (211611/500000)⟩, ⟨478, true, (142561/1000000)⟩, ⟨367, false, (124237/500000)⟩, ⟨17, false, (7516/15625)⟩, ⟨179, true, (5913/62500)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨379, true, (95959/500000)⟩, ⟨67, false, (308493/1000000)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨259, false, (370631/500000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨15, false, (162077404491/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 44, 49, 53, 58, 61, 65, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 83, 84, 86, 88, 90, 91, 92, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 131, [0, 15, 83, 37, 99, 27, 49], ⟨59, true, (92753/500000)⟩⟩, ⟨.polynomial 50, [42, 54, 1, 57, 10, 82, 65], ⟨79, true, (152769/1000000)⟩⟩, ⟨.polynomial 51, [87, 0, 42, 86, 40, 83, 79], ⟨789, true, (82903/500000)⟩⟩, ⟨.polynomial 53, [93, 56, 38, 87, 92, 84, 65], ⟨379, true, (201271/1000000)⟩⟩, ⟨.polynomial 132, [59, 43, 84], ⟨235, false, (735553/1000000)⟩⟩, ⟨.polynomial 133, [53, 79, 99], ⟨25, false, (153693/250000)⟩⟩, ⟨.polynomial 55, [11, 106, 99], ⟨25, true, (16313/40000)⟩⟩, ⟨.polynomial 56, [29, 108, 19], ⟨34, true, (42813/125000)⟩⟩]
def state25 : List Endpoint := [⟨34, true, (42813/125000)⟩, ⟨25, true, (16313/40000)⟩, ⟨25, false, (153693/250000)⟩, ⟨235, false, (735553/1000000)⟩, ⟨379, true, (201271/1000000)⟩, ⟨789, true, (82903/500000)⟩, ⟨79, true, (152769/1000000)⟩, ⟨59, true, (92753/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 57, [30, 31, 95], ⟨13, true, (193967/500000)⟩⟩, ⟨.polynomial 60, [12, 109, 39], ⟨45, true, (8001/20000)⟩⟩, ⟨.polynomial 62, [110, 14, 92], ⟨56, true, (74273/200000)⟩⟩, ⟨.polynomial 134, [0, 84, 109], ⟨568, false, (410241/1000000)⟩⟩, ⟨.polynomial 63, [112, 85, 39], ⟨78, false, (23809/40000)⟩⟩, ⟨.polynomial 64, [36, 111, 30], ⟨18, true, (13369/31250)⟩⟩, ⟨.polynomial 135, [18, 112, 56], ⟨78, true, (107797/250000)⟩⟩, ⟨.polynomial 65, [113, 36, 31], ⟨89, true, (416473/1000000)⟩⟩]
def state26 : List Endpoint := [⟨89, true, (416473/1000000)⟩, ⟨78, true, (107797/250000)⟩, ⟨18, true, (13369/31250)⟩, ⟨78, false, (23809/40000)⟩, ⟨568, false, (410241/1000000)⟩, ⟨56, true, (74273/200000)⟩, ⟨45, true, (8001/20000)⟩, ⟨13, true, (193967/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [111, 110, 24], ⟨245, true, (76831/200000)⟩⟩, ⟨.polynomial 68, [112, 108, 24], ⟨247, true, (10599/31250)⟩⟩, ⟨.polynomial 69, [113, 31, 24], ⟨249, true, (459549/1000000)⟩⟩, ⟨.polynomial 70, [112, 65, 47], ⟨125, true, (43283/100000)⟩⟩, ⟨.polynomial 72, [49, 65, 48], ⟨135, true, (66499/125000)⟩⟩, ⟨.polynomial 136, [50, 17, 102], ⟨359, true, (116533/250000)⟩⟩, ⟨.polynomial 73, [52, 32, 50], ⟨145, true, (160347/500000)⟩⟩, ⟨.polynomial 74, [51, 105, 66], ⟨156, true, (176151/500000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (176151/500000)⟩, ⟨145, true, (160347/500000)⟩, ⟨359, true, (116533/250000)⟩, ⟨135, true, (66499/125000)⟩, ⟨125, true, (43283/100000)⟩, ⟨249, true, (459549/1000000)⟩, ⟨247, true, (10599/31250)⟩, ⟨245, true, (76831/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 75, [52, 51, 26], ⟨158, true, (58873/125000)⟩⟩, ⟨.polynomial 77, [52, 106, 22], ⟨589, true, (445187/1000000)⟩⟩, ⟨.polynomial 81, [12, 13], ⟨17, true, (178891/1000000)⟩⟩, ⟨.polynomial 82, [23, 78], ⟨679, true, (2381/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [22, 121, 128, 33, 130, 108], ⟨37, false, (589507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [23, 122, 129, 34, 62, 126, 49], ⟨378, true, (51301/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [24, 123, 130, 35, 20, 13], ⟨457, true, (118631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [111, 42, 20, 53, 22, 31], ⟨16, true, (186281/1000000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (186281/1000000)⟩, ⟨457, true, (118631/1000000)⟩, ⟨378, true, (51301/500000)⟩, ⟨37, false, (589507/1000000)⟩, ⟨679, true, (2381/15625)⟩, ⟨17, true, (178891/1000000)⟩, ⟨589, true, (445187/1000000)⟩, ⟨158, true, (58873/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨16, true, (186281/1000000)⟩, ⟨457, true, (118631/1000000)⟩, ⟨378, true, (51301/500000)⟩, ⟨37, false, (589507/1000000)⟩, ⟨679, true, (2381/15625)⟩, ⟨17, true, (178891/1000000)⟩, ⟨589, true, (445187/1000000)⟩, ⟨158, true, (58873/125000)⟩, ⟨156, true, (176151/500000)⟩, ⟨145, true, (160347/500000)⟩, ⟨359, true, (116533/250000)⟩, ⟨135, true, (66499/125000)⟩, ⟨125, true, (43283/100000)⟩, ⟨249, true, (459549/1000000)⟩, ⟨247, true, (10599/31250)⟩, ⟨245, true, (76831/200000)⟩, ⟨89, true, (416473/1000000)⟩, ⟨78, true, (107797/250000)⟩, ⟨18, true, (13369/31250)⟩, ⟨568, false, (410241/1000000)⟩, ⟨56, true, (74273/200000)⟩, ⟨13, true, (193967/500000)⟩, ⟨34, true, (42813/125000)⟩, ⟨25, true, (16313/40000)⟩, ⟨25, false, (153693/250000)⟩, ⟨235, false, (735553/1000000)⟩, ⟨379, true, (201271/1000000)⟩, ⟨789, true, (82903/500000)⟩, ⟨59, true, (92753/500000)⟩, ⟨15, true, (2957/20000)⟩, ⟨268, true, (112553/1000000)⟩, ⟨178, true, (1527/8000)⟩, ⟨47, true, (198469/1000000)⟩, ⟨67, true, (37073/200000)⟩, ⟨147, true, (23677/200000)⟩, ⟨356, true, (207051/1000000)⟩, ⟨126, true, (133507/1000000)⟩, ⟨168, true, (77913/500000)⟩, ⟨146, true, (62031/250000)⟩, ⟨148, true, (99899/500000)⟩, ⟨358, true, (115231/1000000)⟩, ⟨36, true, (7247/62500)⟩, ⟨149, true, (122793/1000000)⟩, ⟨189, true, (56729/500000)⟩, ⟨139, true, (31053/250000)⟩, ⟨389, true, (3271/25000)⟩, ⟨138, true, (29689/200000)⟩, ⟨38, true, (103451/1000000)⟩, ⟨569, true, (328099/1000000)⟩, ⟨237, true, (166613/500000)⟩, ⟨48, true, (162367/500000)⟩, ⟨58, true, (752673/1000000)⟩, ⟨35, true, (89733/125000)⟩, ⟨367, true, (59007/500000)⟩, ⟨368, true, (47727/500000)⟩, ⟨478, true, (142561/1000000)⟩, ⟨17, false, (7516/15625)⟩, ⟨458, false, (249/1000)⟩, ⟨67, false, (308493/1000000)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨259, false, (370631/500000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨15, false, (162077404491/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 42, 43, 46, 49, 50, 51, 52, 54, 56, 57, 58, 63, 64, 65, 66, 68, 70, 72, 73, 76, 79, 82, 84, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 35, 20, 41, 99, 44, 83], ⟨169, true, (106393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [81, 88, 1, 42, 23, 90], ⟨346, true, (134097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [82, 89, 2, 43, 53, 42, 9], ⟨568, true, (270299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 90, 3, 44, 20, 5, 34], ⟨678, true, (6621/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [84, 91, 4, 45, 20, 49, 47], ⟨689, true, (161919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 58, 38, 46, 55, 93, 60], ⟨468, true, (149139/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 7, 106, 38, 105, 48, 89], ⟨179, true, (19403/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [82, 89, 40, 107, 59, 42], ⟨357, true, (3479/20000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (3479/20000)⟩, ⟨179, true, (19403/200000)⟩, ⟨468, true, (149139/1000000)⟩, ⟨689, true, (161919/1000000)⟩, ⟨678, true, (6621/40000)⟩, ⟨568, true, (270299/1000000)⟩, ⟨346, true, (134097/1000000)⟩, ⟨169, true, (106393/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [83, 90, 41, 108, 29, 73, 95], ⟨137, false, (449439/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [84, 91, 42, 109, 56, 49, 63], ⟨378, true, (104371/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [85, 92, 43, 110, 60, 95, 4], ⟨478, true, (7357/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,1, false⟩, [86, 93, 44, 111, 40, 19], ⟨157, true, (5879/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [87, 94, 45, 112, 63, 9], ⟨578, true, (192391/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,9, false⟩, [88, 95, 46, 113, 41, 61], ⟨579, true, (48297/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,6, true⟩, [89, 96, 47, 114, 14, 75], ⟨167, false, (45219/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [90, 97, 48, 115, 33, 75, 52], ⟨178, false, (12467/31250)⟩⟩]
def state30 : List Endpoint := [⟨178, false, (12467/31250)⟩, ⟨167, false, (45219/125000)⟩, ⟨579, true, (48297/500000)⟩, ⟨578, true, (192391/1000000)⟩, ⟨157, true, (5879/62500)⟩, ⟨478, true, (7357/50000)⟩, ⟨378, true, (104371/1000000)⟩, ⟨137, false, (449439/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [91, 98, 49, 116, 114, 35], ⟨678, false, (238441/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 8,9, false⟩, [92, 99, 50, 117, 33, 76, 12], ⟨789, false, (317939/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [92, 15, 116, 38, 70, 65], ⟨36, true, (120259/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [93, 16, 117, 39, 48, 37], ⟨16, true, (49343/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [94, 17, 118, 40, 48, 36], ⟨69, true, (196563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [95, 18, 119, 41, 102, 61], ⟨356, false, (356997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,7, true⟩, [96, 19, 120, 42, 25, 14, 12], ⟨367, false, (2137/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [97, 20, 121, 43, 102, 33, 68], ⟨369, false, (279337/1000000)⟩⟩]
def state31 : List Endpoint := [⟨369, false, (279337/1000000)⟩, ⟨367, false, (2137/10000)⟩, ⟨356, false, (356997/1000000)⟩, ⟨69, true, (196563/1000000)⟩, ⟨16, true, (49343/250000)⟩, ⟨36, true, (120259/1000000)⟩, ⟨789, false, (317939/1000000)⟩, ⟨678, false, (238441/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [98, 21, 122, 44, 95, 30], ⟨689, false, (362901/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [99, 12, 42, 125, 99], ⟨78, false, (117843/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,8, false⟩, [100, 13, 43, 126, 103, 83], ⟨478, false, (99899/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 23, 125, 60, 129, 76, 124], ⟨236, true, (32729/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [98, 115, 64, 0, 43, 118, 37], ⟨456, true, (207979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [98, 67, 65, 124, 126, 117, 75], ⟨368, true, (19789/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [96, 67, 60, 66, 44, 64, 19], ⟨467, true, (41173/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [94, 19, 65, 32, 53, 83, 52], ⟨37, true, (218711/500000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (218711/500000)⟩, ⟨467, true, (41173/250000)⟩, ⟨368, true, (19789/200000)⟩, ⟨456, true, (207979/1000000)⟩, ⟨236, true, (32729/250000)⟩, ⟨478, false, (99899/250000)⟩, ⟨78, false, (117843/200000)⟩, ⟨689, false, (362901/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, true, (218711/500000)⟩, ⟨467, true, (41173/250000)⟩, ⟨368, true, (19789/200000)⟩, ⟨456, true, (207979/1000000)⟩, ⟨236, true, (32729/250000)⟩, ⟨478, false, (99899/250000)⟩, ⟨689, false, (362901/1000000)⟩, ⟨369, false, (279337/1000000)⟩, ⟨367, false, (2137/10000)⟩, ⟨356, false, (356997/1000000)⟩, ⟨69, true, (196563/1000000)⟩, ⟨16, true, (49343/250000)⟩, ⟨36, true, (120259/1000000)⟩, ⟨789, false, (317939/1000000)⟩, ⟨678, false, (238441/1000000)⟩, ⟨178, false, (12467/31250)⟩, ⟨167, false, (45219/125000)⟩, ⟨579, true, (48297/500000)⟩, ⟨578, true, (192391/1000000)⟩, ⟨157, true, (5879/62500)⟩, ⟨478, true, (7357/50000)⟩, ⟨137, false, (449439/1000000)⟩, ⟨357, true, (3479/20000)⟩, ⟨179, true, (19403/200000)⟩, ⟨468, true, (149139/1000000)⟩, ⟨689, true, (161919/1000000)⟩, ⟨568, true, (270299/1000000)⟩, ⟨346, true, (134097/1000000)⟩, ⟨169, true, (106393/1000000)⟩, ⟨457, true, (118631/1000000)⟩, ⟨37, false, (589507/1000000)⟩, ⟨679, true, (2381/15625)⟩, ⟨17, true, (178891/1000000)⟩, ⟨158, true, (58873/125000)⟩, ⟨156, true, (176151/500000)⟩, ⟨135, true, (66499/125000)⟩, ⟨125, true, (43283/100000)⟩, ⟨249, true, (459549/1000000)⟩, ⟨568, false, (410241/1000000)⟩, ⟨56, true, (74273/200000)⟩, ⟨25, true, (16313/40000)⟩, ⟨25, false, (153693/250000)⟩, ⟨235, false, (735553/1000000)⟩, ⟨379, true, (201271/1000000)⟩, ⟨789, true, (82903/500000)⟩, ⟨59, true, (92753/500000)⟩, ⟨47, true, (198469/1000000)⟩, ⟨67, true, (37073/200000)⟩, ⟨147, true, (23677/200000)⟩, ⟨356, true, (207051/1000000)⟩, ⟨168, true, (77913/500000)⟩, ⟨146, true, (62031/250000)⟩, ⟨148, true, (99899/500000)⟩, ⟨358, true, (115231/1000000)⟩, ⟨189, true, (56729/500000)⟩, ⟨139, true, (31053/250000)⟩, ⟨38, true, (103451/1000000)⟩, ⟨17, false, (7516/15625)⟩, ⟨67, false, (308493/1000000)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨259, false, (370631/500000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨15, false, (162077404491/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 37, 39, 40, 43, 44, 45, 51, 52, 55, 56, 57, 58, 59, 60, 64, 65, 66, 67, 69, 70, 71, 72, 75, 76, 79, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [62, 17, 82, 29, 94, 36, 90], ⟨127, true, (260073/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [63, 18, 83, 30, 88, 36, 56], ⟨137, true, (289229/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [64, 19, 84, 31, 29, 51, 86], ⟨367, true, (63247/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [65, 20, 85, 32, 66, 84], ⟨157, false, (24431/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [66, 21, 86, 33, 55, 38, 32], ⟨167, true, (95201/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [67, 22, 87, 34, 57, 38, 59], ⟨178, true, (104513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [68, 23, 88, 35, 30, 32, 31], ⟨678, true, (89257/500000)⟩⟩, ⟨.polynomial 0, [4, 87], ⟨35, true, (90793/125000)⟩⟩]
def state33 : List Endpoint := [⟨35, true, (90793/125000)⟩, ⟨678, true, (89257/500000)⟩, ⟨178, true, (104513/500000)⟩, ⟨167, true, (95201/500000)⟩, ⟨157, false, (24431/100000)⟩, ⟨367, true, (63247/500000)⟩, ⟨137, true, (289229/1000000)⟩, ⟨127, true, (260073/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 86, [88, 1], ⟨58, true, (194591/250000)⟩⟩, ⟨.polynomial 88, [21, 20, 94], ⟨13, true, (410631/1000000)⟩⟩, ⟨.polynomial 90, [56, 108, 39], ⟨45, true, (4101/10000)⟩⟩, ⟨.polynomial 91, [110, 107, 35], ⟨48, true, (335139/1000000)⟩⟩, ⟨.polynomial 92, [23, 108, 62], ⟨18, true, (223099/500000)⟩⟩, ⟨.polynomial 93, [60, 109, 6], ⟨78, true, (456879/1000000)⟩⟩, ⟨.polynomial 94, [110, 24, 39], ⟨89, true, (225741/500000)⟩⟩, ⟨.polynomial 96, [19, 104, 12], ⟨237, true, (35041/100000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (35041/100000)⟩, ⟨89, true, (225741/500000)⟩, ⟨78, true, (456879/1000000)⟩, ⟨18, true, (223099/500000)⟩, ⟨48, true, (335139/1000000)⟩, ⟨45, true, (4101/10000)⟩, ⟨13, true, (410631/1000000)⟩, ⟨58, true, (194591/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 5, [109, 108, 19], ⟨245, true, (393979/1000000)⟩⟩, ⟨.polynomial 97, [110, 106, 18], ⟨247, true, (87673/250000)⟩⟩, ⟨.polynomial 99, [109, 17, 37], ⟨125, true, (447137/1000000)⟩⟩, ⟨.polynomial 100, [41, 17, 38], ⟨135, true, (557243/1000000)⟩⟩, ⟨.polynomial 101, [42, 63, 37], ⟨359, true, (94363/200000)⟩⟩, ⟨.polynomial 102, [50, 103, 38], ⟨459, true, (12329/40000)⟩⟩, ⟨.polynomial 103, [41, 102, 17], ⟨156, true, (188733/500000)⟩⟩, ⟨.polynomial 104, [42, 41, 17], ⟨158, true, (495481/1000000)⟩⟩]
def state35 : List Endpoint := [⟨158, true, (495481/1000000)⟩, ⟨156, true, (188733/500000)⟩, ⟨459, true, (12329/40000)⟩, ⟨359, true, (94363/200000)⟩, ⟨135, true, (557243/1000000)⟩, ⟨125, true, (447137/1000000)⟩, ⟨247, true, (87673/250000)⟩, ⟨245, true, (393979/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 105, [104, 41, 55], ⟨569, true, (170989/500000)⟩⟩, ⟨.polynomial 106, [43, 42, 69], ⟨589, true, (454791/1000000)⟩⟩, ⟨.polynomial 7, [18, 122, 82, 65, 99], ⟨36, true, (121161/1000000)⟩⟩, ⟨.polynomial 137, [18, 124, 72, 14, 97], ⟨15, true, (88703/500000)⟩⟩, ⟨.polynomial 9, [128, 81, 20, 123, 70], ⟨38, true, (26601/250000)⟩⟩, ⟨.polynomial 12, [21, 114, 2, 9, 107], ⟨356, true, (41667/200000)⟩⟩, ⟨.polynomial 108, [10, 32, 83, 115, 39], ⟨138, true, (184463/1000000)⟩⟩, ⟨.polynomial 109, [84, 115, 10, 33, 40], ⟨389, true, (80393/500000)⟩⟩]
def state36 : List Endpoint := [⟨389, true, (80393/500000)⟩, ⟨138, true, (184463/1000000)⟩, ⟨356, true, (41667/200000)⟩, ⟨38, true, (26601/250000)⟩, ⟨15, true, (88703/500000)⟩, ⟨36, true, (121161/1000000)⟩, ⟨589, true, (454791/1000000)⟩, ⟨569, true, (170989/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨389, true, (80393/500000)⟩, ⟨138, true, (184463/1000000)⟩, ⟨356, true, (41667/200000)⟩, ⟨38, true, (26601/250000)⟩, ⟨15, true, (88703/500000)⟩, ⟨589, true, (454791/1000000)⟩, ⟨569, true, (170989/500000)⟩, ⟨158, true, (495481/1000000)⟩, ⟨156, true, (188733/500000)⟩, ⟨459, true, (12329/40000)⟩, ⟨135, true, (557243/1000000)⟩, ⟨125, true, (447137/1000000)⟩, ⟨247, true, (87673/250000)⟩, ⟨245, true, (393979/1000000)⟩, ⟨237, true, (35041/100000)⟩, ⟨89, true, (225741/500000)⟩, ⟨78, true, (456879/1000000)⟩, ⟨18, true, (223099/500000)⟩, ⟨48, true, (335139/1000000)⟩, ⟨45, true, (4101/10000)⟩, ⟨13, true, (410631/1000000)⟩, ⟨58, true, (194591/250000)⟩, ⟨35, true, (90793/125000)⟩, ⟨678, true, (89257/500000)⟩, ⟨178, true, (104513/500000)⟩, ⟨167, true, (95201/500000)⟩, ⟨157, false, (24431/100000)⟩, ⟨367, true, (63247/500000)⟩, ⟨137, true, (289229/1000000)⟩, ⟨37, true, (218711/500000)⟩, ⟨467, true, (41173/250000)⟩, ⟨368, true, (19789/200000)⟩, ⟨456, true, (207979/1000000)⟩, ⟨236, true, (32729/250000)⟩, ⟨478, false, (99899/250000)⟩, ⟨689, false, (362901/1000000)⟩, ⟨369, false, (279337/1000000)⟩, ⟨367, false, (2137/10000)⟩, ⟨356, false, (356997/1000000)⟩, ⟨789, false, (317939/1000000)⟩, ⟨678, false, (238441/1000000)⟩, ⟨178, false, (12467/31250)⟩, ⟨167, false, (45219/125000)⟩, ⟨478, true, (7357/50000)⟩, ⟨137, false, (449439/1000000)⟩, ⟨179, true, (19403/200000)⟩, ⟨468, true, (149139/1000000)⟩, ⟨568, true, (270299/1000000)⟩, ⟨37, false, (589507/1000000)⟩, ⟨17, true, (178891/1000000)⟩, ⟨249, true, (459549/1000000)⟩, ⟨568, false, (410241/1000000)⟩, ⟨56, true, (74273/200000)⟩, ⟨25, true, (16313/40000)⟩, ⟨25, false, (153693/250000)⟩, ⟨379, true, (201271/1000000)⟩, ⟨789, true, (82903/500000)⟩, ⟨147, true, (23677/200000)⟩, ⟨168, true, (77913/500000)⟩, ⟨17, false, (7516/15625)⟩, ⟨67, false, (308493/1000000)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨259, false, (370631/500000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨15, false, (162077404491/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 46, 47, 48, 52, 53, 55, 56, 58, 62, 64, 69, 70, 71, 72, 73, 75, 76, 80, 82, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 129, 130, 131, 132] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 110, [19, 92, 98, 13, 54], ⟨457, true, (121637/1000000)⟩⟩, ⟨.polynomial 18, [23, 83, 99, 3, 77], ⟨357, true, (87893/500000)⟩⟩, ⟨.polynomial 21, [6, 7, 23, 85, 64], ⟨59, true, (93859/500000)⟩⟩, ⟨.polynomial 22, [101, 50, 24, 85, 79], ⟨578, true, (197223/1000000)⟩⟩, ⟨.polynomial 138, [102, 10, 1, 86, 80], ⟨579, true, (4981/50000)⟩⟩, ⟨.polynomial 23, [25, 88, 102, 15, 82], ⟨139, true, (138841/1000000)⟩⟩, ⟨.polynomial 112, [23, 89, 103, 13, 83], ⟨189, true, (135083/1000000)⟩⟩, ⟨.polynomial 113, [96, 52, 1, 64, 51], ⟨149, true, (34779/250000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (34779/250000)⟩, ⟨189, true, (135083/1000000)⟩, ⟨139, true, (138841/1000000)⟩, ⟨579, true, (4981/50000)⟩, ⟨578, true, (197223/1000000)⟩, ⟨59, true, (93859/500000)⟩, ⟨357, true, (87893/500000)⟩, ⟨457, true, (121637/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 115, [60, 39, 104, 10, 59], ⟨36, true, (136797/1000000)⟩⟩, ⟨.polynomial 25, [0, 15, 61, 95, 47], ⟨69, true, (28473/125000)⟩⟩, ⟨.polynomial 139, [62, 68, 106, 18, 61], ⟨16, true, (226629/1000000)⟩⟩, ⟨.polynomial 140, [44, 19, 104, 98, 49], ⟨126, true, (162649/1000000)⟩⟩, ⟨.polynomial 141, [39, 58, 43, 42, 52], ⟨346, true, (7373/50000)⟩⟩, ⟨.polynomial 142, [100, 60, 44, 21, 51], ⟨168, true, (21879/125000)⟩⟩, ⟨.polynomial 143, [43, 59, 63, 69, 58], ⟨79, true, (174533/1000000)⟩⟩, ⟨.polynomial 144, [31, 99, 0, 58, 54], ⟨47, true, (214413/1000000)⟩⟩]
def state38 : List Endpoint := [⟨47, true, (214413/1000000)⟩, ⟨79, true, (174533/1000000)⟩, ⟨168, true, (21879/125000)⟩, ⟨346, true, (7373/50000)⟩, ⟨126, true, (162649/1000000)⟩, ⟨16, true, (226629/1000000)⟩, ⟨69, true, (28473/125000)⟩, ⟨36, true, (136797/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 145, [114, 41, 65, 98, 76], ⟨157, true, (111329/1000000)⟩⟩, ⟨.polynomial 116, [66, 73, 33, 62, 58], ⟨79, true, (46363/250000)⟩⟩, ⟨.polynomial 26, [21, 103, 39, 106, 96], ⟨358, true, (59543/500000)⟩⟩, ⟨.polynomial 119, [37, 24, 34, 104, 94], ⟨489, true, (111139/500000)⟩⟩, ⟨.polynomial 146, [66, 44, 63, 6, 60], ⟨148, true, (238751/1000000)⟩⟩, ⟨.polynomial 28, [110, 73, 108, 40, 8, 25, 102], ⟨146, true, (278159/1000000)⟩⟩, ⟨.polynomial 30, [109, 43, 53, 26, 23, 74, 103], ⟨168, true, (183087/1000000)⟩⟩, ⟨.polynomial 120, [54, 20, 23, 75, 109, 44, 104], ⟨689, true, (34821/200000)⟩⟩]
def state39 : List Endpoint := [⟨689, true, (34821/200000)⟩, ⟨168, true, (183087/1000000)⟩, ⟨146, true, (278159/1000000)⟩, ⟨148, true, (238751/1000000)⟩, ⟨489, true, (111139/500000)⟩, ⟨358, true, (59543/500000)⟩, ⟨79, true, (46363/250000)⟩, ⟨157, true, (111329/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 121, [67, 21, 4, 122, 108, 45, 103], ⟨789, true, (174899/1000000)⟩⟩, ⟨.polynomial 31, [35, 121, 33, 28, 112, 46, 98], ⟨356, true, (109709/500000)⟩⟩, ⟨.polynomial 31, [36, 122, 34, 29, 113, 47, 64], ⟨18, true, (460439/1000000)⟩⟩, ⟨.polynomial 126, [72, 40, 111, 38, 19, 119, 96], ⟨147, true, (25023/200000)⟩⟩, ⟨.polynomial 147, [12, 22, 112, 48, 10, 117, 72], ⟨49, true, (347229/1000000)⟩⟩, ⟨.polynomial 37, [81, 30, 125, 39, 50, 116, 109], ⟨568, true, (37157/125000)⟩⟩, ⟨.polynomial 37, [82, 31, 126, 40, 51, 117, 81], ⟨13, true, (469759/1000000)⟩⟩, ⟨.polynomial 40, [63, 25, 37, 120, 40, 118, 98], ⟨469, true, (254217/1000000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (254217/1000000)⟩, ⟨13, true, (469759/1000000)⟩, ⟨568, true, (37157/125000)⟩, ⟨49, true, (347229/1000000)⟩, ⟨147, true, (25023/200000)⟩, ⟨18, true, (460439/1000000)⟩, ⟨356, true, (109709/500000)⟩, ⟨789, true, (174899/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 148, [115, 23, 129, 6, 29, 119, 68], ⟨15, true, (45273/250000)⟩⟩, ⟨.polynomial 127, [0, 88, 116, 62, 130, 31, 77], ⟨59, true, (41597/200000)⟩⟩, ⟨.polynomial 42, [87, 118, 126, 5, 132, 84, 98], ⟨27, true, (259563/1000000)⟩⟩, ⟨.polynomial 128, [2, 15, 8, 44, 56, 27, 97], ⟨49, true, (1781/5000)⟩⟩, ⟨.polynomial 44, [88, 120, 118, 0, 134, 4, 100], ⟨67, true, (13113/62500)⟩⟩, ⟨.polynomial 149, [86, 17, 53, 29, 10, 121, 78], ⟨49, true, (14653/40000)⟩⟩, ⟨.polynomial 150, [21, 18, 34, 30, 45, 122, 102], ⟨178, true, (112897/500000)⟩⟩, ⟨.polynomial 47, [123, 60, 21, 124, 1, 35, 100], ⟨47, true, (23667/100000)⟩⟩]
def state41 : List Endpoint := [⟨47, true, (23667/100000)⟩, ⟨178, true, (112897/500000)⟩, ⟨49, true, (14653/40000)⟩, ⟨67, true, (13113/62500)⟩, ⟨49, true, (1781/5000)⟩, ⟨27, true, (259563/1000000)⟩, ⟨59, true, (41597/200000)⟩, ⟨15, true, (45273/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨47, true, (23667/100000)⟩, ⟨178, true, (112897/500000)⟩, ⟨67, true, (13113/62500)⟩, ⟨27, true, (259563/1000000)⟩, ⟨59, true, (41597/200000)⟩, ⟨13, true, (469759/1000000)⟩, ⟨568, true, (37157/125000)⟩, ⟨147, true, (25023/200000)⟩, ⟨356, true, (109709/500000)⟩, ⟨789, true, (174899/1000000)⟩, ⟨689, true, (34821/200000)⟩, ⟨168, true, (183087/1000000)⟩, ⟨146, true, (278159/1000000)⟩, ⟨148, true, (238751/1000000)⟩, ⟨358, true, (59543/500000)⟩, ⟨157, true, (111329/1000000)⟩, ⟨346, true, (7373/50000)⟩, ⟨126, true, (162649/1000000)⟩, ⟨16, true, (226629/1000000)⟩, ⟨69, true, (28473/125000)⟩, ⟨36, true, (136797/1000000)⟩, ⟨149, true, (34779/250000)⟩, ⟨189, true, (135083/1000000)⟩, ⟨139, true, (138841/1000000)⟩, ⟨579, true, (4981/50000)⟩, ⟨578, true, (197223/1000000)⟩, ⟨357, true, (87893/500000)⟩, ⟨457, true, (121637/1000000)⟩, ⟨389, true, (80393/500000)⟩, ⟨138, true, (184463/1000000)⟩, ⟨156, true, (188733/500000)⟩, ⟨135, true, (557243/1000000)⟩, ⟨247, true, (87673/250000)⟩, ⟨245, true, (393979/1000000)⟩, ⟨237, true, (35041/100000)⟩, ⟨78, true, (456879/1000000)⟩, ⟨48, true, (335139/1000000)⟩, ⟨678, true, (89257/500000)⟩, ⟨167, true, (95201/500000)⟩, ⟨157, false, (24431/100000)⟩, ⟨367, true, (63247/500000)⟩, ⟨137, true, (289229/1000000)⟩, ⟨368, true, (19789/200000)⟩, ⟨456, true, (207979/1000000)⟩, ⟨478, false, (99899/250000)⟩, ⟨689, false, (362901/1000000)⟩, ⟨367, false, (2137/10000)⟩, ⟨356, false, (356997/1000000)⟩, ⟨678, false, (238441/1000000)⟩, ⟨178, false, (12467/31250)⟩, ⟨167, false, (45219/125000)⟩, ⟨478, true, (7357/50000)⟩, ⟨179, true, (19403/200000)⟩, ⟨468, true, (149139/1000000)⟩, ⟨37, false, (589507/1000000)⟩, ⟨17, true, (178891/1000000)⟩, ⟨56, true, (74273/200000)⟩, ⟨25, false, (153693/250000)⟩, ⟨17, false, (7516/15625)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 3, 5, 6, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 48, 50, 52, 53, 54, 56, 58, 63, 65, 66, 67, 68, 71, 72, 74, 75, 77, 78, 80, 81, 82, 83, 85, 86, 88, 89, 92, 94, 99, 101, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 151, [91, 37, 34, 87, 3, 42, 54], ⟨268, true, (3969/31250)⟩⟩, ⟨.polynomial 152, [8, 88, 56, 54, 1, 12, 49], ⟨14, true, (171209/500000)⟩⟩, ⟨.polynomial 130, [77, 89, 90, 8, 6, 13, 47], ⟨15, true, (10247/50000)⟩⟩, ⟨.polynomial 131, [0, 12, 78, 38, 91, 28, 52], ⟨59, true, (242327/1000000)⟩⟩, ⟨.polynomial 53, [86, 56, 35, 80, 85, 28, 66], ⟨379, true, (213751/1000000)⟩⟩, ⟨.polynomial 54, [35, 81, 17, 29, 48, 57, 67], ⟨679, true, (158097/1000000)⟩⟩, ⟨.polynomial 56, [26, 96, 22], ⟨34, true, (377257/1000000)⟩⟩, ⟨.polynomial 153, [27, 63, 15], ⟨35, true, (36379/50000)⟩⟩]
def state42 : List Endpoint := [⟨35, true, (36379/50000)⟩, ⟨34, true, (377257/1000000)⟩, ⟨679, true, (158097/1000000)⟩, ⟨379, true, (213751/1000000)⟩, ⟨59, true, (242327/1000000)⟩, ⟨15, true, (10247/50000)⟩, ⟨14, true, (171209/500000)⟩, ⟨268, true, (3969/31250)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [28, 10, 48], ⟨37, true, (473099/1000000)⟩⟩, ⟨.polynomial 59, [29, 28, 87], ⟨39, true, (457581/1000000)⟩⟩, ⟨.polynomial 60, [10, 99, 37], ⟨45, true, (451307/1000000)⟩⟩, ⟨.polynomial 154, [100, 69, 50], ⟨15, false, (316167/500000)⟩⟩, ⟨.polynomial 62, [101, 14, 86], ⟨56, true, (12369/31250)⟩⟩, ⟨.polynomial 134, [83, 100, 19], ⟨56, false, (9687/20000)⟩⟩, ⟨.polynomial 134, [1, 101, 20], ⟨58, true, (49129/62500)⟩⟩, ⟨.polynomial 134, [2, 85, 102], ⟨568, false, (192899/500000)⟩⟩]
def state43 : List Endpoint := [⟨568, false, (192899/500000)⟩, ⟨58, true, (49129/62500)⟩, ⟨56, false, (9687/20000)⟩, ⟨56, true, (12369/31250)⟩, ⟨15, false, (316167/500000)⟩, ⟨45, true, (451307/1000000)⟩, ⟨39, true, (457581/1000000)⟩, ⟨37, true, (473099/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 63, [105, 86, 41], ⟨78, false, (584383/1000000)⟩⟩, ⟨.polynomial 64, [35, 104, 28], ⟨18, true, (125679/250000)⟩⟩, ⟨.polynomial 135, [20, 105, 55], ⟨78, true, (240661/500000)⟩⟩, ⟨.polynomial 65, [106, 38, 29], ⟨89, true, (494889/1000000)⟩⟩, ⟨.polynomial 72, [46, 61, 35], ⟨135, true, (72043/125000)⟩⟩, ⟨.polynomial 73, [48, 28, 36], ⟨145, true, (358081/1000000)⟩⟩, ⟨.polynomial 74, [37, 96, 60], ⟨156, true, (394731/1000000)⟩⟩, ⟨.polynomial 75, [38, 48, 24], ⟨158, true, (267173/500000)⟩⟩]
def state44 : List Endpoint := [⟨158, true, (267173/500000)⟩, ⟨156, true, (394731/1000000)⟩, ⟨145, true, (358081/1000000)⟩, ⟨135, true, (72043/125000)⟩, ⟨89, true, (494889/1000000)⟩, ⟨78, true, (240661/500000)⟩, ⟨18, true, (125679/250000)⟩, ⟨78, false, (584383/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 76, [98, 48, 18], ⟨569, true, (350717/1000000)⟩⟩, ⟨.polynomial 81, [7, 8], ⟨17, true, (107771/500000)⟩⟩, ⟨.polynomial 155, [69, 73], ⟨345, true, (677/5000)⟩⟩, ⟨.polynomial 156, [75, 77], ⟨178, false, (368887/1000000)⟩⟩, ⟨.polynomial 82, [23, 74], ⟨679, true, (169099/1000000)⟩⟩, ⟨.polynomial 157, [1, 73], ⟨148, false, (605341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [87, 114, 119, 33, 19, 63], ⟨457, true, (127871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [104, 39, 18, 51, 104], ⟨36, false, (125089/500000)⟩⟩]
def state45 : List Endpoint := [⟨36, false, (125089/500000)⟩, ⟨457, true, (127871/1000000)⟩, ⟨148, false, (605341/1000000)⟩, ⟨679, true, (169099/1000000)⟩, ⟨178, false, (368887/1000000)⟩, ⟨345, true, (677/5000)⟩, ⟨17, true, (107771/500000)⟩, ⟨569, true, (350717/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨36, false, (125089/500000)⟩, ⟨457, true, (127871/1000000)⟩, ⟨148, false, (605341/1000000)⟩, ⟨679, true, (169099/1000000)⟩, ⟨178, false, (368887/1000000)⟩, ⟨345, true, (677/5000)⟩, ⟨17, true, (107771/500000)⟩, ⟨569, true, (350717/1000000)⟩, ⟨158, true, (267173/500000)⟩, ⟨156, true, (394731/1000000)⟩, ⟨145, true, (358081/1000000)⟩, ⟨135, true, (72043/125000)⟩, ⟨89, true, (494889/1000000)⟩, ⟨78, true, (240661/500000)⟩, ⟨18, true, (125679/250000)⟩, ⟨568, false, (192899/500000)⟩, ⟨58, true, (49129/62500)⟩, ⟨56, false, (9687/20000)⟩, ⟨56, true, (12369/31250)⟩, ⟨15, false, (316167/500000)⟩, ⟨45, true, (451307/1000000)⟩, ⟨39, true, (457581/1000000)⟩, ⟨37, true, (473099/1000000)⟩, ⟨35, true, (36379/50000)⟩, ⟨34, true, (377257/1000000)⟩, ⟨59, true, (242327/1000000)⟩, ⟨15, true, (10247/50000)⟩, ⟨14, true, (171209/500000)⟩, ⟨268, true, (3969/31250)⟩, ⟨47, true, (23667/100000)⟩, ⟨67, true, (13113/62500)⟩, ⟨13, true, (469759/1000000)⟩, ⟨147, true, (25023/200000)⟩, ⟨356, true, (109709/500000)⟩, ⟨168, true, (183087/1000000)⟩, ⟨146, true, (278159/1000000)⟩, ⟨148, true, (238751/1000000)⟩, ⟨358, true, (59543/500000)⟩, ⟨126, true, (162649/1000000)⟩, ⟨36, true, (136797/1000000)⟩, ⟨149, true, (34779/250000)⟩, ⟨189, true, (135083/1000000)⟩, ⟨139, true, (138841/1000000)⟩, ⟨389, true, (80393/500000)⟩, ⟨138, true, (184463/1000000)⟩, ⟨247, true, (87673/250000)⟩, ⟨48, true, (335139/1000000)⟩, ⟨137, true, (289229/1000000)⟩, ⟨478, true, (7357/50000)⟩, ⟨37, false, (589507/1000000)⟩, ⟨589, false, (34199969/50000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 37, 39, 40, 43, 44, 45, 46, 49, 52, 53, 54, 55, 60, 61, 64, 68, 73, 83, 86, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [64, 33, 18, 39, 31, 26], ⟨16, true, (15453/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [65, 34, 19, 40, 65], ⟨356, false, (332799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 35, 20, 41, 78, 44, 68], ⟨169, true, (56983/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [66, 72, 2, 42, 27, 74], ⟨346, true, (154357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [67, 73, 3, 43, 27, 15], ⟨356, true, (225983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,7, false⟩, [68, 74, 4, 44, 27, 52], ⟨367, true, (64447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [69, 75, 5, 45, 27, 48], ⟨369, true, (11867/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [70, 76, 6, 46, 27, 12, 17], ⟨456, true, (227703/1000000)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (227703/1000000)⟩, ⟨369, true, (11867/125000)⟩, ⟨367, true, (64447/500000)⟩, ⟨356, true, (225983/1000000)⟩, ⟨346, true, (154357/1000000)⟩, ⟨169, true, (56983/500000)⟩, ⟨356, false, (332799/1000000)⟩, ⟨16, true, (15453/62500)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [71, 77, 7, 47, 24, 45, 16], ⟨568, true, (151193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [72, 78, 8, 48, 21, 52, 50], ⟨689, true, (196499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [59, 4, 40, 49, 56, 80, 58], ⟨468, true, (79253/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 12, 88, 40, 87, 51, 77], ⟨179, true, (19843/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [29, 77, 42, 89, 76, 12], ⟨37, false, (581109/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [30, 78, 43, 90, 75, 91], ⟨47, false, (40717/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,1, false⟩, [31, 79, 44, 91, 33, 74], ⟨17, false, (2923/6250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [32, 80, 45, 92, 54, 13], ⟨367, false, (44683/250000)⟩⟩]
def state47 : List Endpoint := [⟨367, false, (44683/250000)⟩, ⟨17, false, (2923/6250)⟩, ⟨47, false, (40717/100000)⟩, ⟨37, false, (581109/1000000)⟩, ⟨179, true, (19843/200000)⟩, ⟨468, true, (79253/500000)⟩, ⟨689, true, (196499/1000000)⟩, ⟨568, true, (151193/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,9, false⟩, [33, 81, 46, 93, 37, 70, 9], ⟨379, false, (175257/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [34, 82, 47, 94, 37, 9], ⟨457, true, (16297/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,1, false⟩, [35, 83, 48, 95, 45, 71, 53], ⟨147, false, (204197/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 84, 49, 96, 65, 87, 8], ⟨478, true, (15207/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,1, false⟩, [37, 85, 50, 97, 46, 29], ⟨157, true, (57571/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [38, 86, 51, 98, 37, 12], ⟨578, true, (208993/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,9, false⟩, [39, 87, 52, 99, 47, 29], ⟨579, true, (11387/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [40, 88, 53, 100, 98, 38], ⟨678, false, (219787/1000000)⟩⟩]
def state48 : List Endpoint := [⟨678, false, (219787/1000000)⟩, ⟨579, true, (11387/100000)⟩, ⟨578, true, (208993/1000000)⟩, ⟨157, true, (57571/500000)⟩, ⟨478, true, (15207/100000)⟩, ⟨147, false, (204197/1000000)⟩, ⟨457, true, (16297/125000)⟩, ⟨379, false, (175257/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 8,9, false⟩, [41, 89, 54, 101, 36, 74, 14], ⟨789, false, (288577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [86, 16, 100, 43, 51, 39], ⟨16, true, (249299/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [87, 17, 101, 44, 51, 38], ⟨69, true, (62433/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [88, 18, 102, 45, 91, 64], ⟨356, false, (163923/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [89, 19, 103, 46, 87, 36], ⟨168, false, (54727/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [90, 7, 42, 106, 90], ⟨78, false, (572613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 65, 68, 103, 104, 100, 74], ⟨368, true, (102807/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [86, 65, 59, 69, 76, 63, 11], ⟨467, true, (180433/1000000)⟩⟩]
def state49 : List Endpoint := [⟨467, true, (180433/1000000)⟩, ⟨368, true, (102807/1000000)⟩, ⟨78, false, (572613/1000000)⟩, ⟨168, false, (54727/200000)⟩, ⟨356, false, (163923/500000)⟩, ⟨69, true, (62433/250000)⟩, ⟨16, true, (249299/1000000)⟩, ⟨789, false, (288577/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨467, true, (180433/1000000)⟩, ⟨368, true, (102807/1000000)⟩, ⟨78, false, (572613/1000000)⟩, ⟨168, false, (54727/200000)⟩, ⟨356, false, (163923/500000)⟩, ⟨69, true, (62433/250000)⟩, ⟨16, true, (249299/1000000)⟩, ⟨789, false, (288577/1000000)⟩, ⟨678, false, (219787/1000000)⟩, ⟨579, true, (11387/100000)⟩, ⟨578, true, (208993/1000000)⟩, ⟨157, true, (57571/500000)⟩, ⟨478, true, (15207/100000)⟩, ⟨147, false, (204197/1000000)⟩, ⟨457, true, (16297/125000)⟩, ⟨379, false, (175257/500000)⟩, ⟨367, false, (44683/250000)⟩, ⟨17, false, (2923/6250)⟩, ⟨47, false, (40717/100000)⟩, ⟨37, false, (581109/1000000)⟩, ⟨179, true, (19843/200000)⟩, ⟨468, true, (79253/500000)⟩, ⟨689, true, (196499/1000000)⟩, ⟨568, true, (151193/500000)⟩, ⟨369, true, (11867/125000)⟩, ⟨356, true, (225983/1000000)⟩, ⟨346, true, (154357/1000000)⟩, ⟨169, true, (56983/500000)⟩, ⟨148, false, (605341/1000000)⟩, ⟨679, true, (169099/1000000)⟩, ⟨178, false, (368887/1000000)⟩, ⟨345, true, (677/5000)⟩, ⟨17, true, (107771/500000)⟩, ⟨158, true, (267173/500000)⟩, ⟨156, true, (394731/1000000)⟩, ⟨135, true, (72043/125000)⟩, ⟨568, false, (192899/500000)⟩, ⟨56, true, (12369/31250)⟩, ⟨59, true, (242327/1000000)⟩, ⟨268, true, (3969/31250)⟩, ⟨67, true, (13113/62500)⟩, ⟨147, true, (25023/200000)⟩, ⟨168, true, (183087/1000000)⟩, ⟨146, true, (278159/1000000)⟩, ⟨148, true, (238751/1000000)⟩, ⟨358, true, (59543/500000)⟩, ⟨36, true, (136797/1000000)⟩, ⟨189, true, (135083/1000000)⟩, ⟨139, true, (138841/1000000)⟩, ⟨138, true, (184463/1000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 34, 35, 36, 37, 38, 40, 41, 43, 47, 50, 57, 60, 62, 64, 66, 67, 68, 69, 71, 73, 74, 76, 83, 84, 85, 88, 90, 92, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [52, 11, 41, 14, 62, 45, 49], ⟨378, true, (121933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [52, 10, 60, 15, 64, 36, 49], ⟨137, true, (32031/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [53, 11, 61, 16, 28, 27, 26], ⟨367, true, (138489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,9, true⟩, [54, 12, 62, 17, 54], ⟨579, false, (21181/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [55, 13, 63, 18, 47, 38, 31], ⟨167, true, (6779/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [56, 14, 64, 19, 49, 38, 52], ⟨178, true, (247531/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [57, 15, 65, 20, 27, 29, 28], ⟨678, true, (40127/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [57, 2, 65, 18, 38, 70, 33], ⟨347, true, (188497/1000000)⟩⟩]
def state50 : List Endpoint := [⟨347, true, (188497/1000000)⟩, ⟨678, true, (40127/200000)⟩, ⟨178, true, (247531/1000000)⟩, ⟨167, true, (6779/31250)⟩, ⟨579, false, (21181/100000)⟩, ⟨367, true, (138489/1000000)⟩, ⟨137, true, (32031/100000)⟩, ⟨378, true, (121933/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 86, [66, 1], ⟨58, true, (160097/200000)⟩⟩, ⟨.polynomial 158, [55, 49, 6], ⟨37, true, (242547/500000)⟩⟩, ⟨.polynomial 89, [56, 15, 34], ⟨39, true, (96293/200000)⟩⟩, ⟨.polynomial 92, [17, 78, 53], ⟨18, true, (262693/500000)⟩⟩, ⟨.polynomial 93, [52, 79, 5], ⟨78, true, (503443/1000000)⟩⟩, ⟨.polynomial 93, [15, 80, 6], ⟨67, false, (139489/500000)⟩⟩, ⟨.polynomial 97, [79, 78, 14], ⟨247, true, (366433/1000000)⟩⟩, ⟨.polynomial 159, [79, 54, 8], ⟨278, true, (420643/1000000)⟩⟩]
def state51 : List Endpoint := [⟨278, true, (420643/1000000)⟩, ⟨247, true, (366433/1000000)⟩, ⟨67, false, (139489/500000)⟩, ⟨78, true, (503443/1000000)⟩, ⟨18, true, (262693/500000)⟩, ⟨39, true, (96293/200000)⟩, ⟨37, true, (242547/500000)⟩, ⟨58, true, (160097/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 103, [27, 74, 11], ⟨156, true, (42507/100000)⟩⟩, ⟨.polynomial 104, [28, 27, 11], ⟨158, true, (285833/500000)⟩⟩, ⟨.polynomial 105, [76, 27, 47], ⟨569, true, (375969/1000000)⟩⟩, ⟨.polynomial 137, [10, 87, 57, 7, 73], ⟨15, true, (230687/1000000)⟩⟩, ⟨.polynomial 160, [66, 18, 10, 81, 36], ⟨13, true, (497567/1000000)⟩⟩, ⟨.polynomial 161, [67, 69, 10, 82, 78], ⟨369, true, (49181/500000)⟩⟩, ⟨.polynomial 162, [83, 21, 20, 23, 38], ⟨138, true, (30961/125000)⟩⟩, ⟨.polynomial 163, [2, 43, 91, 21, 40], ⟨139, true, (677/4000)⟩⟩]
def state52 : List Endpoint := [⟨139, true, (677/4000)⟩, ⟨138, true, (30961/125000)⟩, ⟨369, true, (49181/500000)⟩, ⟨13, true, (497567/1000000)⟩, ⟨15, true, (230687/1000000)⟩, ⟨569, true, (375969/1000000)⟩, ⟨158, true, (285833/500000)⟩, ⟨156, true, (42507/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨139, true, (677/4000)⟩, ⟨138, true, (30961/125000)⟩, ⟨369, true, (49181/500000)⟩, ⟨15, true, (230687/1000000)⟩, ⟨569, true, (375969/1000000)⟩, ⟨158, true, (285833/500000)⟩, ⟨156, true, (42507/100000)⟩, ⟨278, true, (420643/1000000)⟩, ⟨247, true, (366433/1000000)⟩, ⟨67, false, (139489/500000)⟩, ⟨78, true, (503443/1000000)⟩, ⟨37, true, (242547/500000)⟩, ⟨58, true, (160097/200000)⟩, ⟨347, true, (188497/1000000)⟩, ⟨678, true, (40127/200000)⟩, ⟨178, true, (247531/1000000)⟩, ⟨167, true, (6779/31250)⟩, ⟨579, false, (21181/100000)⟩, ⟨367, true, (138489/1000000)⟩, ⟨137, true, (32031/100000)⟩, ⟨467, true, (180433/1000000)⟩, ⟨368, true, (102807/1000000)⟩, ⟨78, false, (572613/1000000)⟩, ⟨168, false, (54727/200000)⟩, ⟨356, false, (163923/500000)⟩, ⟨789, false, (288577/1000000)⟩, ⟨678, false, (219787/1000000)⟩, ⟨478, true, (15207/100000)⟩, ⟨147, false, (204197/1000000)⟩, ⟨379, false, (175257/500000)⟩, ⟨367, false, (44683/250000)⟩, ⟨47, false, (40717/100000)⟩, ⟨37, false, (581109/1000000)⟩, ⟨179, true, (19843/200000)⟩, ⟨468, true, (79253/500000)⟩, ⟨169, true, (56983/500000)⟩, ⟨148, false, (605341/1000000)⟩, ⟨679, true, (169099/1000000)⟩, ⟨178, false, (368887/1000000)⟩, ⟨17, true, (107771/500000)⟩, ⟨568, false, (192899/500000)⟩, ⟨56, true, (12369/31250)⟩, ⟨147, true, (25023/200000)⟩, ⟨36, true, (136797/1000000)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨16, false, (407137906693/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 36, 37, 39, 40, 42, 43, 44, 45, 51, 52, 53, 54, 56, 60, 61, 65, 70, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 164, [43, 49, 41, 18, 9], ⟨356, true, (242087/1000000)⟩⟩, ⟨.polynomial 115, [42, 22, 57, 0, 41], ⟨36, true, (163831/1000000)⟩⟩, ⟨.polynomial 25, [0, 6, 43, 4, 26], ⟨69, true, (306631/1000000)⟩⟩, ⟨.polynomial 165, [1, 38, 0, 55, 49], ⟨369, true, (115901/1000000)⟩⟩, ⟨.polynomial 166, [45, 18, 60, 53, 44], ⟨67, true, (228259/1000000)⟩⟩, ⟨.polynomial 166, [46, 19, 61, 54, 14], ⟨568, true, (315659/1000000)⟩⟩, ⟨.polynomial 141, [24, 40, 27, 26, 32], ⟨346, true, (92137/500000)⟩⟩, ⟨.polynomial 142, [59, 1, 28, 13, 30], ⟨356, true, (53397/200000)⟩⟩]
def state53 : List Endpoint := [⟨356, true, (53397/200000)⟩, ⟨346, true, (92137/500000)⟩, ⟨568, true, (315659/1000000)⟩, ⟨67, true, (228259/1000000)⟩, ⟨369, true, (115901/1000000)⟩, ⟨69, true, (306631/1000000)⟩, ⟨36, true, (163831/1000000)⟩, ⟨356, true, (242087/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 167, [29, 12, 4, 2, 32], ⟨689, true, (22949/100000)⟩⟩, ⟨.polynomial 168, [61, 23, 30, 25, 32], ⟨367, true, (149691/1000000)⟩⟩, ⟨.polynomial 168, [62, 24, 31, 26, 40], ⟨168, true, (114587/500000)⟩⟩, ⟨.polynomial 169, [63, 2, 32, 46, 34], ⟨369, true, (60407/500000)⟩⟩, ⟨.polynomial 170, [33, 49, 0, 26, 42], ⟨689, true, (46577/200000)⟩⟩, ⟨.polynomial 171, [24, 62, 71, 3, 22], ⟨357, true, (211611/1000000)⟩⟩, ⟨.polynomial 172, [46, 40, 24, 4, 9], ⟨378, false, (114693/500000)⟩⟩, ⟨.polynomial 173, [54, 42, 25, 57, 53], ⟨47, true, (259607/1000000)⟩⟩]
def state54 : List Endpoint := [⟨47, true, (259607/1000000)⟩, ⟨378, false, (114693/500000)⟩, ⟨357, true, (211611/1000000)⟩, ⟨689, true, (46577/200000)⟩, ⟨369, true, (60407/500000)⟩, ⟨168, true, (114587/500000)⟩, ⟨367, true, (149691/1000000)⟩, ⟨689, true, (22949/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 174, [0, 49, 55, 66, 44], ⟨79, true, (14019/62500)⟩⟩, ⟨.polynomial 144, [27, 67, 0, 44, 42], ⟨47, true, (56089/200000)⟩⟩, ⟨.polynomial 144, [28, 68, 1, 45, 49], ⟨789, true, (99381/500000)⟩⟩, ⟨.polynomial 145, [77, 35, 58, 68, 28], ⟨157, true, (18021/125000)⟩⟩, ⟨.polynomial 175, [78, 34, 30, 69, 29], ⟨578, true, (234711/1000000)⟩⟩, ⟨.polynomial 176, [43, 38, 79, 2, 0], ⟨79, false, (437987/1000000)⟩⟩, ⟨.polynomial 117, [35, 55, 41, 72, 51], ⟨147, true, (138341/1000000)⟩⟩, ⟨.polynomial 177, [0, 2, 50, 3, 61], ⟨457, true, (147453/1000000)⟩⟩]
def state55 : List Endpoint := [⟨457, true, (147453/1000000)⟩, ⟨147, true, (138341/1000000)⟩, ⟨79, false, (437987/1000000)⟩, ⟨578, true, (234711/1000000)⟩, ⟨157, true, (18021/125000)⟩, ⟨789, true, (99381/500000)⟩, ⟨47, true, (56089/200000)⟩, ⟨79, true, (14019/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨457, true, (147453/1000000)⟩, ⟨147, true, (138341/1000000)⟩, ⟨79, false, (437987/1000000)⟩, ⟨578, true, (234711/1000000)⟩, ⟨157, true, (18021/125000)⟩, ⟨789, true, (99381/500000)⟩, ⟨47, true, (56089/200000)⟩, ⟨378, false, (114693/500000)⟩, ⟨357, true, (211611/1000000)⟩, ⟨689, true, (46577/200000)⟩, ⟨168, true, (114587/500000)⟩, ⟨356, true, (53397/200000)⟩, ⟨346, true, (92137/500000)⟩, ⟨139, true, (677/4000)⟩, ⟨138, true, (30961/125000)⟩, ⟨15, true, (230687/1000000)⟩, ⟨158, true, (285833/500000)⟩, ⟨278, true, (420643/1000000)⟩, ⟨247, true, (366433/1000000)⟩, ⟨78, true, (503443/1000000)⟩, ⟨37, true, (242547/500000)⟩, ⟨58, true, (160097/200000)⟩, ⟨678, true, (40127/200000)⟩, ⟨178, true, (247531/1000000)⟩, ⟨167, true, (6779/31250)⟩, ⟨368, true, (102807/1000000)⟩, ⟨78, false, (572613/1000000)⟩, ⟨789, false, (288577/1000000)⟩, ⟨678, false, (219787/1000000)⟩, ⟨478, true, (15207/100000)⟩, ⟨147, false, (204197/1000000)⟩, ⟨179, true, (19843/200000)⟩, ⟨468, true, (79253/500000)⟩, ⟨148, false, (605341/1000000)⟩, ⟨178, false, (368887/1000000)⟩, ⟨568, false, (192899/500000)⟩, ⟨56, true, (12369/31250)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 16, 17, 24, 25, 27, 29, 31, 32, 34, 35, 36, 38, 39, 40, 45, 46, 49, 50, 51, 52, 57, 58, 60, 62, 64, 65, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 178, [0, 31, 42, 4, 30], ⟨579, true, (17163/125000)⟩⟩, ⟨.polynomial 179, [30, 0, 43, 4, 28], ⟨457, true, (73997/500000)⟩⟩, ⟨.polynomial 180, [6, 7, 5, 33, 36], ⟨579, true, (140807/1000000)⟩⟩, ⟨.polynomial 181, [24, 13, 51, 19, 38], ⟨18, true, (613313/1000000)⟩⟩, ⟨.polynomial 182, [25, 27, 0, 7, 30], ⟨158, true, (597429/1000000)⟩⟩, ⟨.polynomial 183, [26, 27, 53, 8, 31], ⟨568, true, (159299/500000)⟩⟩, ⟨.polynomial 184, [54, 11, 25, 15, 34], ⟨89, true, (154387/250000)⟩⟩, ⟨.polynomial 185, [54, 36, 24, 52, 14], ⟨248, true, (46439/200000)⟩⟩]
def state56 : List Endpoint := [⟨248, true, (46439/200000)⟩, ⟨89, true, (154387/250000)⟩, ⟨568, true, (159299/500000)⟩, ⟨158, true, (597429/1000000)⟩, ⟨18, true, (613313/1000000)⟩, ⟨579, true, (140807/1000000)⟩, ⟨457, true, (73997/500000)⟩, ⟨579, true, (17163/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 186, [53, 3, 22, 51, 41], ⟨358, true, (129837/1000000)⟩⟩, ⟨.polynomial 187, [0, 31, 34, 12, 44], ⟨378, true, (130067/1000000)⟩⟩, ⟨.polynomial 188, [35, 33, 0, 20, 38], ⟨138, true, (125703/500000)⟩⟩, ⟨.polynomial 146, [43, 34, 40, 21, 39], ⟨148, true, (337079/1000000)⟩⟩, ⟨.polynomial 189, [44, 17, 41, 21, 40], ⟨489, true, (12179/40000)⟩⟩, ⟨.polynomial 190, [7, 18, 16, 22, 41], ⟨589, true, (536819/1000000)⟩⟩, ⟨.polynomial 191, [63, 19, 7, 45, 16], ⟨189, true, (91047/500000)⟩⟩, ⟨.polynomial 192, [57, 1, 2, 12, 52], ⟨789, true, (106617/500000)⟩⟩]
def state57 : List Endpoint := [⟨789, true, (106617/500000)⟩, ⟨189, true, (91047/500000)⟩, ⟨589, true, (536819/1000000)⟩, ⟨489, true, (12179/40000)⟩, ⟨148, true, (337079/1000000)⟩, ⟨138, true, (125703/500000)⟩, ⟨378, true, (130067/1000000)⟩, ⟨358, true, (129837/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 193, [17, 37, 45, 31, 4, 66, 55], ⟨178, true, (128383/500000)⟩⟩, ⟨.polynomial 194, [60, 37, 8, 23, 62, 67, 43], ⟨345, true, (157479/1000000)⟩⟩, ⟨.polynomial 195, [42, 10, 1, 64, 28, 36, 46], ⟨124, true, (22497/31250)⟩⟩, ⟨.polynomial 196, [3, 0, 4, 37, 50, 11, 57], ⟨178, true, (277751/1000000)⟩⟩, ⟨.polynomial 197, [61, 65, 42, 2, 23, 32, 55], ⟨347, true, (216423/1000000)⟩⟩, ⟨.polynomial 198, [45, 66, 1, 33, 31, 0, 49], ⟨134, true, (68791/125000)⟩⟩, ⟨.polynomial 199, [46, 13, 2, 33, 32, 30, 50], ⟨135, true, (686193/1000000)⟩⟩, ⟨.polynomial 37, [59, 12, 71, 0, 44, 67, 63], ⟨568, true, (366753/1000000)⟩⟩]
def state58 : List Endpoint := [⟨568, true, (366753/1000000)⟩, ⟨135, true, (686193/1000000)⟩, ⟨134, true, (68791/125000)⟩, ⟨347, true, (216423/1000000)⟩, ⟨178, true, (277751/1000000)⟩, ⟨124, true, (22497/31250)⟩, ⟨345, true, (157479/1000000)⟩, ⟨178, true, (128383/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨568, true, (366753/1000000)⟩, ⟨135, true, (686193/1000000)⟩, ⟨134, true, (68791/125000)⟩, ⟨138, true, (125703/500000)⟩, ⟨579, true, (140807/1000000)⟩, ⟨457, true, (73997/500000)⟩, ⟨578, true, (234711/1000000)⟩, ⟨139, true, (677/4000)⟩, ⟨58, true, (160097/200000)⟩, ⟨678, false, (219787/1000000)⟩, ⟨568, false, (192899/500000)⟩, ⟨56, true, (12369/31250)⟩, ⟨459, false, (217592576647/500000000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 13, 21, 22, 27, 37, 45, 52, 59, 60, 61, 64, 65, 66, 68, 72] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 37, [10, 13, 11, 3, 8, 16, 17], ⟨135, false, (818957/1000000)⟩⟩, ⟨.polynomial 41, [6, 8, 5, 3, 16, 2, 13], ⟨137, true, (19113/50000)⟩⟩, ⟨.polynomial 200, [11, 1, 8, 18, 2, 0, 5], ⟨567, false, (7149/100000)⟩⟩]
def state59 : List Endpoint := [⟨567, false, (7149/100000)⟩, ⟨137, true, (19113/50000)⟩, ⟨135, false, (818957/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 17) (u := 0) (low := (93/1000)) (high := (7149/100000))
    hstate59 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmmmpmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpmpmpp
