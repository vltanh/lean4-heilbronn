module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmppmmpp

/-! The scalar contradiction of the BC/SH route BoundsRpmppmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmppmmppp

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3336601590937/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-23915029118949/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((9664014289/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-220752961/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((932976903477/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-22272188333433/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-536822891/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-178988323/1250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-15064164779/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-47933282779/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2119927082859/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1712749703477/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-118904100229/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-475002270482847/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb19 := (Bracket.fact (2,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨146, false, (33131449/50200000)⟩, ⟨369, false, (22833255653729/50200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨259, false, (189/251)⟩, ⟨257, false, (398934847399/627500000000)⟩, ⟨256, false, (926291852733/3137500000000)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨236, false, (78119937/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨68, false, (72746583/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨36, false, (4062805489/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65634225889439/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (58063861/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (136223331/787512500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (22833255653729/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((22833255653729/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,6) true (66544621/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((66544621/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,7) true (398934847399/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 7 true
              [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((398934847399/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) true (926291852733/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 6 true
              [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((926291852733/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (651289169/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((651289169/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (78119937/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((78119937/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (72746583/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((72746583/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52658471271/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52658471271/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (4062805489/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((4062805489/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (88892181/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((88892181/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (138765501/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-138765501/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (65634225889439/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-65634225889439/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (58063861/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-58063861/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (136223331/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-136223331/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (6428541543771107/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-6428541543771107/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (3931747833/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3931747833/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(-1,[125, 267]), (-1,[256, 127]), (1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (1,[567, 123]), (-1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 53, 50], ⟨156, false, (641021/1000000)⟩⟩, ⟨.polynomial 1, [73, 63, 72, 64, 13], ⟨36, true, (26529/250000)⟩⟩, ⟨.polynomial 2, [59, 52, 58, 55, 9], ⟨246, true, (97493/1000000)⟩⟩, ⟨.polynomial 3, [57, 51, 56, 52, 8], ⟨126, true, (28781/250000)⟩⟩, ⟨.polynomial 4, [76, 47, 75, 48, 27], ⟨389, true, (27599/250000)⟩⟩, ⟨.polynomial 5, [78, 45, 3, 47, 26], ⟨356, true, (88767/500000)⟩⟩, ⟨.polynomial 6, [4, 44, 77, 46, 27], ⟨369, true, (142651/1000000)⟩⟩, ⟨.polynomial 7, [49, 43, 48, 47, 10], ⟨138, true, (56639/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (56639/500000)⟩, ⟨369, true, (142651/1000000)⟩, ⟨356, true, (88767/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨126, true, (28781/250000)⟩, ⟨246, true, (97493/1000000)⟩, ⟨36, true, (26529/250000)⟩, ⟨156, false, (641021/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 36, 4, 39, 7], ⟨127, true, (29347/250000)⟩⟩, ⟨.polynomial 9, [7, 36, 71, 49, 10], ⟨16, true, (15267/125000)⟩⟩, ⟨.polynomial 10, [78, 39, 70, 44, 26], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 11, [82, 36, 72, 4, 24], ⟨379, true, (41039/250000)⟩⟩, ⟨.polynomial 12, [74, 7, 72, 5, 31], ⟨689, true, (155731/1000000)⟩⟩, ⟨.polynomial 13, [79, 2, 73, 46, 31], ⟨589, true, (111679/1000000)⟩⟩, ⟨.polynomial 14, [75, 1, 74, 39, 27], ⟨789, true, (83361/500000)⟩⟩, ⟨.polynomial 15, [72, 5, 50, 89, 69, 84, 23], ⟨56, true, (22169/200000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (22169/200000)⟩, ⟨789, true, (83361/500000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨689, true, (155731/1000000)⟩, ⟨379, true, (41039/250000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨16, true, (15267/125000)⟩, ⟨127, true, (29347/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [56, 76, 43, 88, 54, 79, 31], ⟨369, true, (7899/50000)⟩⟩, ⟨.polynomial 17, [86, 9, 80, 62, 85, 57, 38], ⟨468, true, (12047/100000)⟩⟩, ⟨.polynomial 18, [15, 57, 66, 63, 73, 58, 29], ⟨467, true, (59123/500000)⟩⟩, ⟨.polynomial 19, [72, 58, 67, 61, 71, 59, 30], ⟨567, true, (130321/1000000)⟩⟩, ⟨.polynomial 20, [73, 58, 67, 62, 71, 60, 31], ⟨569, true, (156531/1000000)⟩⟩, ⟨.polynomial 21, [93, 46, 16, 85, 81, 58, 40], ⟨678, true, (101139/1000000)⟩⟩, ⟨.polynomial 22, [20, 12, 62], ⟨13, true, (80313/250000)⟩⟩, ⟨.polynomial 23, [42, 84, 11], ⟨37, false, (144083/250000)⟩⟩]
def state2 : List Endpoint := [⟨37, false, (144083/250000)⟩, ⟨13, true, (80313/250000)⟩, ⟨678, true, (101139/1000000)⟩, ⟨569, true, (156531/1000000)⟩, ⟨567, true, (130321/1000000)⟩, ⟨467, true, (59123/500000)⟩, ⟨468, true, (12047/100000)⟩, ⟨369, true, (7899/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 87, 6], ⟨48, true, (30647/100000)⟩⟩, ⟨.polynomial 25, [22, 73, 6], ⟨247, true, (308739/1000000)⟩⟩, ⟨.polynomial 26, [79, 74, 6], ⟨257, true, (316321/1000000)⟩⟩, ⟨.polynomial 27, [80, 74, 6], ⟨259, true, (342531/1000000)⟩⟩, ⟨.polynomial 28, [60, 9, 56], ⟨146, true, (152123/500000)⟩⟩, ⟨.polynomial 29, [56, 29], ⟨149, true, (49501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 24, 14, 28, 5, 74, 64], ⟨468, true, (68119/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [52, 71, 21, 29, 101, 77, 66], ⟨456, true, (65287/500000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (65287/500000)⟩, ⟨468, true, (68119/500000)⟩, ⟨149, true, (49501/500000)⟩, ⟨146, true, (152123/500000)⟩, ⟨259, true, (342531/1000000)⟩, ⟨257, true, (316321/1000000)⟩, ⟨247, true, (308739/1000000)⟩, ⟨48, true, (30647/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨456, true, (65287/500000)⟩, ⟨468, true, (68119/500000)⟩, ⟨149, true, (49501/500000)⟩, ⟨146, true, (152123/500000)⟩, ⟨259, true, (342531/1000000)⟩, ⟨257, true, (316321/1000000)⟩, ⟨247, true, (308739/1000000)⟩, ⟨37, false, (144083/250000)⟩, ⟨13, true, (80313/250000)⟩, ⟨678, true, (101139/1000000)⟩, ⟨567, true, (130321/1000000)⟩, ⟨369, true, (7899/50000)⟩, ⟨789, true, (83361/500000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨127, true, (29347/250000)⟩, ⟨389, true, (27599/250000)⟩, ⟨126, true, (28781/250000)⟩, ⟨246, true, (97493/1000000)⟩, ⟨36, true, (26529/250000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨259, false, (189/251)⟩, ⟨256, false, (926291852733/3137500000000)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨236, false, (78119937/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨68, false, (72746583/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨36, false, (4062805489/12600200000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (136223331/787512500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 17, 18, 23, 27, 28, 29, 30, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 69, 71, 72, 74, 76, 79, 80, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 103, 104, 107, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [7, 48, 65, 18, 61, 15, 12], ⟨689, true, (10747/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [34, 44, 67, 68, 69, 1, 4], ⟨467, true, (128061/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,3, true⟩, [31, 40, 64, 67, 38, 37], ⟨37, false, (284841/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [32, 41, 65, 68, 33, 31], ⟨78, false, (589413/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, true⟩, [33, 42, 66, 69, 41, 30, 29], ⟨237, false, (29403/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [34, 43, 67, 70, 74, 16], ⟨379, true, (167163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 15, 70, 71, 78, 66, 65], ⟨236, true, (122347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 55, 61, 0, 78, 15, 73], ⟨16, true, (129097/1000000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (129097/1000000)⟩, ⟨236, true, (122347/1000000)⟩, ⟨379, true, (167163/1000000)⟩, ⟨237, false, (29403/50000)⟩, ⟨78, false, (589413/1000000)⟩, ⟨37, false, (284841/500000)⟩, ⟨467, true, (128061/1000000)⟩, ⟨689, true, (10747/50000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [32, 11, 24, 25, 12, 53, 50], ⟨569, true, (5613/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [33, 53, 23, 15, 67, 32], ⟨257, false, (302671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [34, 54, 24, 16, 14, 55, 52], ⟨579, true, (29869/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [1, 21, 65, 66, 67, 25], ⟨126, true, (24931/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [33, 3, 65, 67, 36, 59, 14], ⟨146, false, (126501/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [34, 4, 66, 68, 36, 55], ⟨156, false, (38203/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [1, 55, 12, 58, 72, 37, 36], ⟨257, false, (150449/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [1, 56, 25, 58, 71, 3], ⟨127, true, (31139/250000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (31139/250000)⟩, ⟨257, false, (150449/250000)⟩, ⟨156, false, (38203/62500)⟩, ⟨146, false, (126501/200000)⟩, ⟨126, true, (24931/200000)⟩, ⟨579, true, (29869/250000)⟩, ⟨257, false, (302671/500000)⟩, ⟨569, true, (5613/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [25, 54], ⟨89, true, (700989/1000000)⟩⟩, ⟨.polynomial 31, [35, 9, 67], ⟨13, true, (328213/1000000)⟩⟩, ⟨.polynomial 32, [86, 82, 19], ⟨48, true, (161119/500000)⟩⟩, ⟨.polynomial 33, [86, 81, 8], ⟨59, true, (76369/250000)⟩⟩, ⟨.polynomial 34, [13, 74, 68], ⟨237, true, (308347/1000000)⟩⟩, ⟨.polynomial 0, [44, 76, 9], ⟨156, false, (304683/500000)⟩⟩, ⟨.polynomial 35, [77, 75, 13], ⟨259, true, (22851/62500)⟩⟩, ⟨.polynomial 36, [72, 17, 62], ⟨139, true, (353163/1000000)⟩⟩]
def state6 : List Endpoint := [⟨139, true, (353163/1000000)⟩, ⟨259, true, (22851/62500)⟩, ⟨156, false, (304683/500000)⟩, ⟨237, true, (308347/1000000)⟩, ⟨59, true, (76369/250000)⟩, ⟨48, true, (161119/500000)⟩, ⟨13, true, (328213/1000000)⟩, ⟨89, true, (700989/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [68, 22, 65], ⟨146, true, (314061/1000000)⟩⟩, ⟨.polynomial 2, [83, 13, 82, 80, 48], ⟨246, true, (52057/500000)⟩⟩, ⟨.polynomial 3, [82, 80, 81, 10, 11], ⟨126, true, (126497/1000000)⟩⟩, ⟨.polynomial 8, [83, 68, 0, 70, 5], ⟨127, true, (62611/500000)⟩⟩, ⟨.polynomial 10, [9, 41, 11, 74, 60], ⟨489, true, (28859/250000)⟩⟩, ⟨.polynomial 13, [9, 0, 12, 74, 63], ⟨589, true, (24037/200000)⟩⟩, ⟨.polynomial 14, [92, 29, 13, 68, 59], ⟨789, true, (179711/1000000)⟩⟩, ⟨.polynomial 16, [81, 14, 71, 101, 7, 95, 62], ⟨369, true, (168003/1000000)⟩⟩]
def state7 : List Endpoint := [⟨369, true, (168003/1000000)⟩, ⟨789, true, (179711/1000000)⟩, ⟨589, true, (24037/200000)⟩, ⟨489, true, (28859/250000)⟩, ⟨127, true, (62611/500000)⟩, ⟨126, true, (126497/1000000)⟩, ⟨246, true, (52057/500000)⟩, ⟨146, true, (314061/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨369, true, (168003/1000000)⟩, ⟨789, true, (179711/1000000)⟩, ⟨589, true, (24037/200000)⟩, ⟨489, true, (28859/250000)⟩, ⟨127, true, (62611/500000)⟩, ⟨126, true, (126497/1000000)⟩, ⟨246, true, (52057/500000)⟩, ⟨146, true, (314061/1000000)⟩, ⟨259, true, (22851/62500)⟩, ⟨237, true, (308347/1000000)⟩, ⟨48, true, (161119/500000)⟩, ⟨13, true, (328213/1000000)⟩, ⟨89, true, (700989/1000000)⟩, ⟨237, false, (29403/50000)⟩, ⟨78, false, (589413/1000000)⟩, ⟨37, false, (284841/500000)⟩, ⟨467, true, (128061/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨257, true, (316321/1000000)⟩, ⟨389, true, (27599/250000)⟩, ⟨36, true, (26529/250000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (136223331/787512500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 27, 28, 29, 30, 32, 37, 47, 50, 51, 52, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [35, 11, 56, 46, 57, 45, 21], ⟨67, true, (11797/125000)⟩⟩, ⟨.polynomial 19, [52, 46, 51, 48, 19, 47, 27], ⟨567, true, (6779/50000)⟩⟩, ⟨.polynomial 21, [65, 37, 21, 1, 14, 46, 35], ⟨678, true, (102101/1000000)⟩⟩, ⟨.polynomial 39, [2, 59, 38], ⟨69, true, (35047/125000)⟩⟩, ⟨.polynomial 25, [10, 54, 20], ⟨247, true, (13007/40000)⟩⟩, ⟨.polynomial 40, [28, 56, 10], ⟨156, false, (151881/250000)⟩⟩, ⟨.polynomial 26, [57, 56, 4], ⟨257, true, (16079/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [22, 51, 6, 27, 19, 26, 8], ⟨689, true, (219721/1000000)⟩⟩]
def state8 : List Endpoint := [⟨689, true, (219721/1000000)⟩, ⟨257, true, (16079/50000)⟩, ⟨156, false, (151881/250000)⟩, ⟨247, true, (13007/40000)⟩, ⟨69, true, (35047/125000)⟩, ⟨678, true, (102101/1000000)⟩, ⟨567, true, (6779/50000)⟩, ⟨67, true, (11797/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [41, 8, 4, 28, 18, 56, 11], ⟨468, true, (142063/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 49, 68, 69, 70, 26, 16], ⟨467, true, (32361/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [38, 45, 66, 9, 72, 10], ⟨379, true, (16913/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [39, 46, 67, 10, 21, 2, 14], ⟨478, true, (40309/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [26, 9, 70, 11, 77, 21, 67], ⟨236, true, (63489/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [40, 5, 9, 71, 76, 75], ⟨36, true, (106277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [27, 58, 64, 1, 78, 25, 73], ⟨16, true, (65099/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [39, 22, 20, 21, 23, 57, 54], ⟨569, true, (95341/500000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (95341/500000)⟩, ⟨16, true, (65099/500000)⟩, ⟨36, true, (106277/1000000)⟩, ⟨236, true, (63489/500000)⟩, ⟨478, true, (40309/250000)⟩, ⟨379, true, (16913/100000)⟩, ⟨467, true, (32361/250000)⟩, ⟨468, true, (142063/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [40, 57, 20, 11, 70, 39], ⟨257, false, (149101/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 58, 21, 12, 25, 59, 56], ⟨579, true, (4877/40000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [1, 16, 68, 69, 70, 22], ⟨126, true, (25549/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [13, 57, 17, 59, 71, 0], ⟨127, true, (125793/1000000)⟩⟩, ⟨.polynomial 30, [17, 55], ⟨89, true, (701951/1000000)⟩⟩, ⟨.polynomial 31, [7, 6, 67], ⟨13, true, (13179/40000)⟩⟩, ⟨.polynomial 32, [83, 80, 13], ⟨48, true, (328063/1000000)⟩⟩, ⟨.polynomial 33, [83, 79, 5], ⟨59, true, (12317/40000)⟩⟩]
def state10 : List Endpoint := [⟨59, true, (12317/40000)⟩, ⟨48, true, (328063/1000000)⟩, ⟨13, true, (13179/40000)⟩, ⟨89, true, (701951/1000000)⟩, ⟨127, true, (125793/1000000)⟩, ⟨126, true, (25549/200000)⟩, ⟨579, true, (4877/40000)⟩, ⟨257, false, (149101/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [11, 74, 68], ⟨237, true, (156489/500000)⟩⟩, ⟨.polynomial 0, [48, 76, 6], ⟨156, false, (151569/250000)⟩⟩, ⟨.polynomial 35, [77, 75, 10], ⟨259, true, (188341/500000)⟩⟩, ⟨.polynomial 36, [72, 16, 63], ⟨139, true, (35513/100000)⟩⟩, ⟨.polynomial 37, [69, 18, 66], ⟨146, true, (78861/250000)⟩⟩, ⟨.polynomial 2, [83, 10, 82, 80, 52], ⟨246, true, (2619/25000)⟩⟩, ⟨.polynomial 3, [82, 80, 81, 10, 13], ⟨126, true, (63917/500000)⟩⟩, ⟨.polynomial 8, [83, 69, 0, 71, 5], ⟨127, true, (25213/200000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (25213/200000)⟩, ⟨126, true, (63917/500000)⟩, ⟨246, true, (2619/25000)⟩, ⟨146, true, (78861/250000)⟩, ⟨139, true, (35513/100000)⟩, ⟨259, true, (188341/500000)⟩, ⟨156, false, (151569/250000)⟩, ⟨237, true, (156489/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 10, [9, 34, 11, 75, 62], ⟨489, true, (14933/125000)⟩⟩, ⟨.polynomial 13, [9, 0, 12, 75, 65], ⟨589, true, (61057/500000)⟩⟩, ⟨.polynomial 14, [90, 26, 13, 69, 62], ⟨789, true, (180837/1000000)⟩⟩, ⟨.polynomial 16, [81, 14, 72, 98, 7, 93, 64], ⟨369, true, (33673/200000)⟩⟩, ⟨.polynomial 38, [71, 14, 92, 82, 32, 81, 57], ⟨67, true, (23683/250000)⟩⟩, ⟨.polynomial 19, [88, 82, 87, 84, 30, 83, 63], ⟨567, true, (136321/1000000)⟩⟩, ⟨.polynomial 21, [101, 73, 57, 1, 17, 82, 71], ⟨678, true, (20451/200000)⟩⟩, ⟨.polynomial 41, [25, 2, 83], ⟨37, true, (294009/1000000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (294009/1000000)⟩, ⟨678, true, (20451/200000)⟩, ⟨567, true, (136321/1000000)⟩, ⟨67, true, (23683/250000)⟩, ⟨369, true, (33673/200000)⟩, ⟨789, true, (180837/1000000)⟩, ⟨589, true, (61057/500000)⟩, ⟨489, true, (14933/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨37, true, (294009/1000000)⟩, ⟨678, true, (20451/200000)⟩, ⟨567, true, (136321/1000000)⟩, ⟨67, true, (23683/250000)⟩, ⟨369, true, (33673/200000)⟩, ⟨789, true, (180837/1000000)⟩, ⟨589, true, (61057/500000)⟩, ⟨489, true, (14933/125000)⟩, ⟨127, true, (25213/200000)⟩, ⟨126, true, (63917/500000)⟩, ⟨246, true, (2619/25000)⟩, ⟨146, true, (78861/250000)⟩, ⟨259, true, (188341/500000)⟩, ⟨237, true, (156489/500000)⟩, ⟨48, true, (328063/1000000)⟩, ⟨13, true, (13179/40000)⟩, ⟨89, true, (701951/1000000)⟩, ⟨36, true, (106277/1000000)⟩, ⟨478, true, (40309/250000)⟩, ⟨379, true, (16913/100000)⟩, ⟨467, true, (32361/250000)⟩, ⟨78, false, (589413/1000000)⟩, ⟨37, false, (284841/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (136223331/787512500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 26, 28, 29, 30, 54, 55, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [3, 60, 39], ⟨69, true, (70183/250000)⟩⟩, ⟨.polynomial 25, [11, 55, 21], ⟨247, true, (81801/250000)⟩⟩, ⟨.polynomial 40, [29, 57, 11], ⟨156, false, (606187/1000000)⟩⟩, ⟨.polynomial 26, [58, 57, 5], ⟨257, true, (322321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [26, 52, 7, 21, 18, 56, 22], ⟨468, true, (144103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [27, 53, 8, 22, 21, 29, 10], ⟨689, true, (220107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [43, 25, 66, 6, 44, 35], ⟨237, false, (588039/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 51, 69, 70, 71, 30, 18], ⟨467, true, (129639/1000000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (129639/1000000)⟩, ⟨237, false, (588039/1000000)⟩, ⟨689, true, (220107/1000000)⟩, ⟨468, true, (144103/1000000)⟩, ⟨257, true, (322321/1000000)⟩, ⟨156, false, (606187/1000000)⟩, ⟨247, true, (81801/250000)⟩, ⟨69, true, (70183/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [40, 47, 68, 11, 73, 12], ⟨379, true, (169201/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [41, 48, 69, 12, 23, 4, 16], ⟨478, true, (82613/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [31, 11, 71, 13, 78, 23, 69], ⟨236, true, (127709/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [42, 5, 10, 72, 77, 76], ⟨36, true, (53159/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 60, 66, 1, 79, 27, 74], ⟨16, true, (130399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 24, 22, 23, 25, 59, 56], ⟨569, true, (39019/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [42, 59, 22, 12, 72, 41], ⟨257, false, (297721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [43, 60, 23, 13, 27, 61, 58], ⟨579, true, (123099/1000000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (123099/1000000)⟩, ⟨257, false, (297721/500000)⟩, ⟨569, true, (39019/200000)⟩, ⟨16, true, (130399/1000000)⟩, ⟨36, true, (53159/500000)⟩, ⟨236, true, (127709/1000000)⟩, ⟨478, true, (82613/500000)⟩, ⟨379, true, (169201/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [1, 18, 70, 71, 72, 24], ⟨126, true, (128083/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [14, 59, 19, 61, 73, 0], ⟨127, true, (63061/500000)⟩⟩, ⟨.polynomial 30, [19, 57], ⟨89, true, (140421/200000)⟩⟩, ⟨.polynomial 31, [7, 6, 69], ⟨13, true, (329717/1000000)⟩⟩, ⟨.polynomial 32, [84, 81, 15], ⟨48, true, (330103/1000000)⟩⟩, ⟨.polynomial 33, [84, 81, 5], ⟨59, true, (309099/1000000)⟩⟩, ⟨.polynomial 34, [11, 76, 70], ⟨237, true, (313709/1000000)⟩⟩, ⟨.polynomial 0, [50, 78, 6], ⟨156, false, (302969/500000)⟩⟩]
def state15 : List Endpoint := [⟨156, false, (302969/500000)⟩, ⟨237, true, (313709/1000000)⟩, ⟨59, true, (309099/1000000)⟩, ⟨48, true, (330103/1000000)⟩, ⟨13, true, (329717/1000000)⟩, ⟨89, true, (140421/200000)⟩, ⟨127, true, (63061/500000)⟩, ⟨126, true, (128083/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 35, [79, 77, 10], ⟨259, true, (76219/200000)⟩⟩, ⟨.polynomial 36, [74, 16, 65], ⟨139, true, (355201/1000000)⟩⟩, ⟨.polynomial 37, [71, 18, 68], ⟨146, true, (315639/1000000)⟩⟩, ⟨.polynomial 2, [85, 10, 84, 82, 54], ⟨246, true, (104831/1000000)⟩⟩, ⟨.polynomial 3, [84, 82, 83, 10, 13], ⟨126, true, (128091/1000000)⟩⟩, ⟨.polynomial 8, [85, 71, 0, 73, 5], ⟨127, true, (5047/40000)⟩⟩, ⟨.polynomial 10, [9, 36, 11, 77, 64], ⟨489, true, (60243/500000)⟩⟩, ⟨.polynomial 13, [9, 0, 12, 77, 67], ⟨589, true, (122677/1000000)⟩⟩]
def state16 : List Endpoint := [⟨589, true, (122677/1000000)⟩, ⟨489, true, (60243/500000)⟩, ⟨127, true, (5047/40000)⟩, ⟨126, true, (128091/1000000)⟩, ⟨246, true, (104831/1000000)⟩, ⟨146, true, (315639/1000000)⟩, ⟨139, true, (355201/1000000)⟩, ⟨259, true, (76219/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨589, true, (122677/1000000)⟩, ⟨489, true, (60243/500000)⟩, ⟨127, true, (5047/40000)⟩, ⟨126, true, (128091/1000000)⟩, ⟨246, true, (104831/1000000)⟩, ⟨146, true, (315639/1000000)⟩, ⟨139, true, (355201/1000000)⟩, ⟨259, true, (76219/200000)⟩, ⟨237, true, (313709/1000000)⟩, ⟨48, true, (330103/1000000)⟩, ⟨13, true, (329717/1000000)⟩, ⟨89, true, (140421/200000)⟩, ⟨36, true, (53159/500000)⟩, ⟨478, true, (82613/500000)⟩, ⟨379, true, (169201/1000000)⟩, ⟨467, true, (129639/1000000)⟩, ⟨689, true, (220107/1000000)⟩, ⟨257, true, (322321/1000000)⟩, ⟨69, true, (70183/250000)⟩, ⟨37, false, (284841/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (136223331/787512500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 20, 22, 23, 24, 26, 28, 31, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 14, [57, 16, 11, 36, 29], ⟨789, true, (180943/1000000)⟩⟩, ⟨.polynomial 16, [48, 12, 39, 64, 7, 59, 31], ⟨369, true, (168393/1000000)⟩⟩, ⟨.polynomial 38, [38, 12, 59, 49, 20, 48, 24], ⟨67, true, (23703/250000)⟩⟩, ⟨.polynomial 19, [55, 49, 54, 51, 20, 50, 30], ⟨567, true, (68213/500000)⟩⟩, ⟨.polynomial 21, [67, 40, 25, 1, 15, 49, 38], ⟨678, true, (102283/1000000)⟩⟩, ⟨.polynomial 41, [17, 2, 50], ⟨37, true, (29413/100000)⟩⟩, ⟨.polynomial 39, [3, 63, 42], ⟨69, true, (70203/250000)⟩⟩, ⟨.polynomial 25, [11, 58, 22], ⟨247, true, (32747/100000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (32747/100000)⟩, ⟨69, true, (70203/250000)⟩, ⟨37, true, (29413/100000)⟩, ⟨678, true, (102283/1000000)⟩, ⟨567, true, (68213/500000)⟩, ⟨67, true, (23703/250000)⟩, ⟨369, true, (168393/1000000)⟩, ⟨789, true, (180943/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [32, 60, 11], ⟨156, false, (60593/100000)⟩⟩, ⟨.polynomial 26, [61, 60, 5], ⟨257, true, (161213/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [29, 55, 7, 22, 19, 59, 23], ⟨468, true, (72593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [30, 56, 8, 23, 22, 32, 10], ⟨689, true, (220157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [46, 26, 69, 6, 75, 40], ⟨78, false, (589379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [47, 27, 70, 7, 48, 39], ⟨237, false, (117601/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 55, 73, 74, 75, 34, 19], ⟨467, true, (64833/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [44, 51, 72, 12, 77, 13], ⟨379, true, (84603/500000)⟩⟩]
def state18 : List Endpoint := [⟨379, true, (84603/500000)⟩, ⟨467, true, (64833/500000)⟩, ⟨237, false, (117601/200000)⟩, ⟨78, false, (589379/1000000)⟩, ⟨689, true, (220157/1000000)⟩, ⟨468, true, (72593/500000)⟩, ⟨257, true, (161213/500000)⟩, ⟨156, false, (60593/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [45, 52, 73, 13, 25, 5, 17], ⟨478, true, (8323/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 12, 75, 14, 82, 25, 73], ⟨236, true, (63913/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [46, 6, 11, 76, 81, 80], ⟨36, true, (106327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 64, 70, 1, 83, 29, 78], ⟨16, true, (130439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 25, 23, 24, 27, 63, 60], ⟨569, true, (196747/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [46, 63, 23, 13, 76, 45], ⟨257, false, (148829/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 64, 24, 14, 29, 65, 62], ⟨579, true, (7723/62500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [1, 19, 74, 75, 76, 25], ⟨126, true, (128127/1000000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (128127/1000000)⟩, ⟨579, true, (7723/62500)⟩, ⟨257, false, (148829/250000)⟩, ⟨569, true, (196747/1000000)⟩, ⟨16, true, (130439/1000000)⟩, ⟨36, true, (106327/1000000)⟩, ⟨236, true, (63913/500000)⟩, ⟨478, true, (8323/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [15, 63, 20, 65, 77, 0], ⟨127, true, (63091/500000)⟩⟩, ⟨.polynomial 30, [20, 61], ⟨89, true, (702133/1000000)⟩⟩, ⟨.polynomial 31, [7, 6, 73], ⟨13, true, (164883/500000)⟩⟩, ⟨.polynomial 32, [88, 85, 16], ⟨48, true, (165593/500000)⟩⟩, ⟨.polynomial 33, [88, 85, 5], ⟨59, true, (4837/15625)⟩⟩, ⟨.polynomial 34, [11, 80, 74], ⟨237, true, (156913/500000)⟩⟩, ⟨.polynomial 0, [54, 82, 6], ⟨156, false, (302947/500000)⟩⟩, ⟨.polynomial 35, [83, 81, 10], ⟨259, true, (382747/1000000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (382747/1000000)⟩, ⟨156, false, (302947/500000)⟩, ⟨237, true, (156913/500000)⟩, ⟨59, true, (4837/15625)⟩, ⟨48, true, (165593/500000)⟩, ⟨13, true, (164883/500000)⟩, ⟨89, true, (702133/1000000)⟩, ⟨127, true, (63091/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨259, true, (382747/1000000)⟩, ⟨156, false, (302947/500000)⟩, ⟨237, true, (156913/500000)⟩, ⟨59, true, (4837/15625)⟩, ⟨48, true, (165593/500000)⟩, ⟨13, true, (164883/500000)⟩, ⟨89, true, (702133/1000000)⟩, ⟨127, true, (63091/500000)⟩, ⟨126, true, (128127/1000000)⟩, ⟨257, false, (148829/250000)⟩, ⟨36, true, (106327/1000000)⟩, ⟨478, true, (8323/50000)⟩, ⟨379, true, (84603/500000)⟩, ⟨467, true, (64833/500000)⟩, ⟨689, true, (220157/1000000)⟩, ⟨257, true, (161213/500000)⟩, ⟨69, true, (70203/250000)⟩, ⟨589, true, (122677/1000000)⟩, ⟨37, false, (284841/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨23, false, (88892181/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (136223331/787512500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 15, 16, 17, 20, 22, 25, 32, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [45, 12, 36], ⟨139, true, (177603/500000)⟩⟩, ⟨.polynomial 37, [42, 14, 39], ⟨146, true, (157833/500000)⟩⟩, ⟨.polynomial 2, [56, 10, 55, 53, 25], ⟨246, true, (2621/25000)⟩⟩, ⟨.polynomial 3, [55, 53, 54, 10, 12], ⟨126, true, (2002/15625)⟩⟩, ⟨.polynomial 8, [56, 42, 0, 44, 5], ⟨127, true, (12619/100000)⟩⟩, ⟨.polynomial 10, [9, 22, 11, 48, 35], ⟨489, true, (120853/1000000)⟩⟩, ⟨.polynomial 13, [9, 0, 12, 48, 38], ⟨589, true, (122883/1000000)⟩⟩, ⟨.polynomial 14, [63, 21, 13, 42, 35], ⟨789, true, (180959/1000000)⟩⟩]
def state21 : List Endpoint := [⟨789, true, (180959/1000000)⟩, ⟨589, true, (122883/1000000)⟩, ⟨489, true, (120853/1000000)⟩, ⟨127, true, (12619/100000)⟩, ⟨126, true, (2002/15625)⟩, ⟨246, true, (2621/25000)⟩, ⟨146, true, (157833/500000)⟩, ⟨139, true, (177603/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [54, 14, 45, 70, 7, 65, 37], ⟨369, true, (168397/1000000)⟩⟩, ⟨.polynomial 38, [44, 14, 65, 55, 25, 54, 30], ⟨67, true, (9483/100000)⟩⟩, ⟨.polynomial 19, [61, 55, 60, 57, 25, 56, 36], ⟨567, true, (136441/1000000)⟩⟩, ⟨.polynomial 21, [73, 46, 31, 1, 17, 55, 44], ⟨678, true, (102289/1000000)⟩⟩, ⟨.polynomial 41, [22, 2, 56], ⟨37, true, (294157/1000000)⟩⟩, ⟨.polynomial 39, [3, 69, 48], ⟨69, true, (28083/100000)⟩⟩, ⟨.polynomial 25, [11, 64, 27], ⟨247, true, (163753/500000)⟩⟩, ⟨.polynomial 26, [66, 65, 4], ⟨257, true, (322441/1000000)⟩⟩]
def state22 : List Endpoint := [⟨257, true, (322441/1000000)⟩, ⟨247, true, (163753/500000)⟩, ⟨69, true, (28083/100000)⟩, ⟨37, true, (294157/1000000)⟩, ⟨678, true, (102289/1000000)⟩, ⟨567, true, (136441/1000000)⟩, ⟨67, true, (9483/100000)⟩, ⟨369, true, (168397/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [34, 60, 6, 26, 20, 64, 27], ⟨468, true, (72797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [35, 61, 7, 27, 23, 37, 9], ⟨689, true, (110083/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [51, 30, 74, 5, 80, 45], ⟨78, false, (294687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [52, 31, 75, 6, 53, 44], ⟨237, false, (588003/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 60, 78, 79, 80, 39, 18], ⟨467, true, (12967/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [49, 56, 77, 11, 82, 12], ⟨379, true, (169207/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [50, 57, 78, 12, 26, 5, 16], ⟨478, true, (6679/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 11, 80, 13, 87, 25, 78], ⟨236, true, (25569/200000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (25569/200000)⟩, ⟨478, true, (6679/40000)⟩, ⟨379, true, (169207/1000000)⟩, ⟨467, true, (12967/100000)⟩, ⟨237, false, (588003/1000000)⟩, ⟨78, false, (294687/500000)⟩, ⟨689, true, (110083/500000)⟩, ⟨468, true, (72797/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [51, 6, 10, 81, 86, 85], ⟨36, true, (106329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 69, 75, 1, 88, 30, 83], ⟨16, true, (130447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 24, 22, 23, 26, 68, 65], ⟨569, true, (197351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [51, 68, 22, 12, 81, 50], ⟨257, false, (595299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 69, 23, 13, 28, 70, 67], ⟨579, true, (123743/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [1, 18, 79, 80, 81, 24], ⟨126, true, (128133/1000000)⟩⟩, ⟨.polynomial 30, [18, 65], ⟨89, true, (702139/1000000)⟩⟩, ⟨.polynomial 31, [6, 5, 77], ⟨13, true, (20611/62500)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (20611/62500)⟩, ⟨89, true, (702139/1000000)⟩, ⟨126, true, (128133/1000000)⟩, ⟨579, true, (123743/1000000)⟩, ⟨257, false, (595299/1000000)⟩, ⟨569, true, (197351/1000000)⟩, ⟨16, true, (130447/1000000)⟩, ⟨36, true, (106329/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨13, true, (20611/62500)⟩, ⟨89, true, (702139/1000000)⟩, ⟨126, true, (128133/1000000)⟩, ⟨579, true, (123743/1000000)⟩, ⟨569, true, (197351/1000000)⟩, ⟨36, true, (106329/1000000)⟩, ⟨236, true, (25569/200000)⟩, ⟨478, true, (6679/40000)⟩, ⟨379, true, (169207/1000000)⟩, ⟨467, true, (12967/100000)⟩, ⟨237, false, (588003/1000000)⟩, ⟨689, true, (110083/500000)⟩, ⟨468, true, (72797/500000)⟩, ⟨257, true, (322441/1000000)⟩, ⟨69, true, (28083/100000)⟩, ⟨589, true, (122883/1000000)⟩, ⟨37, false, (284841/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (136223331/787512500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 25, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [54, 51, 12], ⟨48, true, (165797/500000)⟩⟩, ⟨.polynomial 33, [54, 51, 4], ⟨59, true, (309743/1000000)⟩⟩, ⟨.polynomial 34, [8, 46, 40], ⟨237, true, (62769/200000)⟩⟩, ⟨.polynomial 0, [24, 48, 5], ⟨156, false, (9467/15625)⟩⟩, ⟨.polynomial 35, [49, 47, 8], ⟨259, true, (383351/1000000)⟩⟩, ⟨.polynomial 37, [40, 14, 37], ⟨146, true, (31567/100000)⟩⟩, ⟨.polynomial 2, [54, 8, 53, 51, 27], ⟨246, true, (104841/1000000)⟩⟩, ⟨.polynomial 8, [53, 39, 9, 41, 3], ⟨127, true, (7887/62500)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (7887/62500)⟩, ⟨246, true, (104841/1000000)⟩, ⟨146, true, (31567/100000)⟩, ⟨259, true, (383351/1000000)⟩, ⟨156, false, (9467/15625)⟩, ⟨237, true, (62769/200000)⟩, ⟨59, true, (309743/1000000)⟩, ⟨48, true, (165797/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 10, [7, 23, 9, 45, 34], ⟨489, true, (120989/1000000)⟩⟩, ⟨.polynomial 13, [7, 0, 10, 45, 37], ⟨589, true, (1537/12500)⟩⟩, ⟨.polynomial 14, [60, 21, 11, 40, 35], ⟨789, true, (90481/500000)⟩⟩, ⟨.polynomial 38, [41, 11, 61, 51, 25, 50, 30], ⟨67, true, (94833/1000000)⟩⟩, ⟨.polynomial 19, [57, 51, 56, 53, 25, 52, 35], ⟨567, true, (136443/1000000)⟩⟩, ⟨.polynomial 21, [69, 43, 31, 1, 14, 51, 42], ⟨678, true, (10229/100000)⟩⟩, ⟨.polynomial 41, [19, 2, 52], ⟨37, true, (147081/500000)⟩⟩, ⟨.polynomial 39, [3, 65, 45], ⟨69, true, (280833/1000000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (280833/1000000)⟩, ⟨37, true, (147081/500000)⟩, ⟨678, true, (10229/100000)⟩, ⟨567, true, (136443/1000000)⟩, ⟨67, true, (94833/1000000)⟩, ⟨789, true, (90481/500000)⟩, ⟨589, true, (1537/12500)⟩, ⟨489, true, (120989/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 25, [9, 60, 25], ⟨247, true, (327511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [33, 55, 5, 22, 16, 59, 24], ⟨468, true, (145757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [34, 56, 6, 23, 19, 36, 7], ⟨689, true, (27521/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [48, 27, 69, 4, 75, 43], ⟨78, false, (589373/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 54, 72, 73, 74, 37, 14], ⟨467, true, (129671/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [46, 51, 71, 9, 20, 3, 12], ⟨478, true, (16717/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 8, 73, 10, 80, 19, 71], ⟨236, true, (15981/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [47, 4, 7, 74, 79, 78], ⟨36, true, (10633/100000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (10633/100000)⟩, ⟨236, true, (15981/125000)⟩, ⟨478, true, (16717/100000)⟩, ⟨467, true, (129671/1000000)⟩, ⟨78, false, (589373/1000000)⟩, ⟨689, true, (27521/125000)⟩, ⟨468, true, (145757/1000000)⟩, ⟨247, true, (327511/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨36, true, (10633/100000)⟩, ⟨236, true, (15981/125000)⟩, ⟨478, true, (16717/100000)⟩, ⟨467, true, (129671/1000000)⟩, ⟨468, true, (145757/1000000)⟩, ⟨247, true, (327511/1000000)⟩, ⟨69, true, (280833/1000000)⟩, ⟨678, true, (10229/100000)⟩, ⟨567, true, (136443/1000000)⟩, ⟨589, true, (1537/12500)⟩, ⟨127, true, (7887/62500)⟩, ⟨246, true, (104841/1000000)⟩, ⟨146, true, (31567/100000)⟩, ⟨259, true, (383351/1000000)⟩, ⟨13, true, (20611/62500)⟩, ⟨126, true, (128133/1000000)⟩, ⟨237, false, (588003/1000000)⟩, ⟨37, false, (284841/500000)⟩, ⟨139, false, (69/100)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (136223331/787512500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 6, 7, 8, 10, 11, 14, 16, 17, 18, 19, 24, 26, 34, 40, 43, 44, 45, 46, 49, 50, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [16, 32, 37, 1, 49, 14, 45], ⟨16, true, (130449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [22, 13, 16, 12, 14, 31, 29], ⟨569, true, (19757/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [23, 31, 12, 7, 43, 22], ⟨257, false, (595297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [24, 32, 13, 8, 16, 33, 31], ⟨579, true, (123807/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [1, 12, 41, 42, 43, 14], ⟨126, true, (64067/500000)⟩⟩, ⟨.polynomial 30, [12, 30], ⟨89, true, (35107/50000)⟩⟩, ⟨.polynomial 31, [6, 5, 40], ⟨13, true, (329779/1000000)⟩⟩, ⟨.polynomial 32, [54, 51, 11], ⟨48, true, (331757/1000000)⟩⟩]
def state28 : List Endpoint := [⟨48, true, (331757/1000000)⟩, ⟨13, true, (329779/1000000)⟩, ⟨89, true, (35107/50000)⟩, ⟨126, true, (64067/500000)⟩, ⟨579, true, (123807/1000000)⟩, ⟨257, false, (595297/1000000)⟩, ⟨569, true, (19757/100000)⟩, ⟨16, true, (130449/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 33, [54, 51, 4], ⟨59, true, (309807/1000000)⟩⟩, ⟨.polynomial 34, [10, 46, 41], ⟨237, true, (39231/125000)⟩⟩, ⟨.polynomial 35, [48, 46, 8], ⟨259, true, (38357/100000)⟩⟩, ⟨.polynomial 37, [40, 14, 38], ⟨146, true, (315671/1000000)⟩⟩, ⟨.polynomial 2, [53, 7, 52, 50, 32], ⟨246, true, (52421/500000)⟩⟩, ⟨.polynomial 10, [5, 22, 7, 44, 36], ⟨489, true, (121041/1000000)⟩⟩, ⟨.polynomial 13, [5, 0, 8, 44, 38], ⟨589, true, (30747/250000)⟩⟩, ⟨.polynomial 38, [40, 8, 58, 49, 21, 48, 33], ⟨67, true, (47417/500000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (47417/500000)⟩, ⟨589, true, (30747/250000)⟩, ⟨489, true, (121041/1000000)⟩, ⟨246, true, (52421/500000)⟩, ⟨146, true, (315671/1000000)⟩, ⟨259, true, (38357/100000)⟩, ⟨237, true, (39231/125000)⟩, ⟨59, true, (309807/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 25, [3, 53, 19], ⟨247, true, (327513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [34, 49, 1, 17, 9, 52, 19], ⟨468, true, (7291/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [40, 43, 61, 2, 10, 0, 4], ⟨478, true, (83623/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [40, 7, 14, 6, 8, 49, 47], ⟨569, true, (197649/1000000)⟩⟩, ⟨.polynomial 32, [67, 64, 2], ⟨48, true, (16591/50000)⟩⟩, ⟨.polynomial 35, [59, 57, 1], ⟨259, true, (383649/1000000)⟩⟩, ⟨.polynomial 10, [1, 7, 16, 53, 45], ⟨489, true, (6053/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [40, 55, 7, 23, 2, 58, 4], ⟨468, true, (36461/250000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (36461/250000)⟩, ⟨489, true, (6053/50000)⟩, ⟨259, true, (383649/1000000)⟩, ⟨48, true, (16591/50000)⟩, ⟨569, true, (197649/1000000)⟩, ⟨478, true, (83623/500000)⟩, ⟨468, true, (7291/50000)⟩, ⟨247, true, (327513/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨468, true, (36461/250000)⟩, ⟨489, true, (6053/50000)⟩, ⟨259, true, (383649/1000000)⟩, ⟨48, true, (16591/50000)⟩, ⟨247, true, (327513/1000000)⟩, ⟨67, true, (47417/500000)⟩, ⟨246, true, (52421/500000)⟩, ⟨146, true, (315671/1000000)⟩, ⟨237, true, (39231/125000)⟩, ⟨89, true, (35107/50000)⟩, ⟨126, true, (64067/500000)⟩, ⟨36, true, (10633/100000)⟩, ⟨127, true, (7887/62500)⟩, ⟨37, false, (284841/500000)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨124, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 7, 8, 11, 12, 14, 18, 19, 24, 34, 41, 43, 45, 46, 49, 50, 52, 53, 54, 56, 58, 59, 60, 62, 63, 66, 67, 68, 70, 71, 72, 74] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [16, 17, 29, 5, 3, 0, 1], ⟨478, true, (6691/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [16, 8, 11, 7, 3, 22, 20], ⟨569, true, (197677/1000000)⟩⟩, ⟨.polynomial 32, [34, 32, 2], ⟨48, true, (82961/250000)⟩⟩, ⟨.polynomial 35, [29, 28, 1], ⟨259, true, (383677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [17, 26, 9, 15, 1, 28, 3], ⟨468, true, (72927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [20, 12, 15, 11, 1, 26, 24], ⟨569, true, (197687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [21, 26, 18, 10, 2, 27, 25], ⟨579, true, (61921/500000)⟩⟩, ⟨.polynomial 32, [39, 37, 2], ⟨48, true, (165927/500000)⟩⟩]
def state31 : List Endpoint := [⟨48, true, (165927/500000)⟩, ⟨579, true, (61921/500000)⟩, ⟨569, true, (197687/1000000)⟩, ⟨468, true, (72927/500000)⟩, ⟨259, true, (383677/1000000)⟩, ⟨48, true, (82961/250000)⟩, ⟨569, true, (197677/1000000)⟩, ⟨478, true, (6691/40000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [39, 37, 1], ⟨59, true, (154921/500000)⟩⟩, ⟨.polynomial 35, [35, 34, 3], ⟨259, true, (383687/1000000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (383687/1000000)⟩, ⟨59, true, (154921/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-165927/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-154921/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-383687/1000000),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]),(-1,[4])]
def factor7 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation15
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation15
def factor15 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation16
def factor16 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation17
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation17
def factor17 : Polynomial := [((66544621/125500000),[4, 13]), ((95983401/125500000),[2, 13]), ((-66544621/125500000),[12]), ((-95983401/125500000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]
def factor18 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor20 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-35107/50000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-39231/125000),[])]
def factor25 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (165927/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((165927/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (154921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((154921/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (383687/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((383687/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation15.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation15.rel.index facts true).getD [] = (CoordinateRelation15.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.rel.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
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
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (66544621/125500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((66544621/125500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor17
    norm_num [CoordinateRelation17.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (35107/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((35107/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (39231/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((39231/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((126633/1000000),(464703/1000000)), ((141597/1000000),(23769/50000)), ((181199/250000),(13686/15625)), ((116141/250000),(13686/15625)), ((181199/250000),(13686/15625)), ((545313/1000000),(35053/40000)), ((349643/1000000),(136607/250000)), ((43807/200000),(81887/200000)), ((30891/200000),(205319/500000)), ((233023/500000),(783303/1000000)), ((435249/500000),1), ((126633/1000000),(134529/250000)), ((2481/20000),(12309/25000)), ((847361/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((26241/200000),(5949/12500)), ((717351/1000000),(220/251)), ((452989/1000000),(220/251)), ((724729/1000000),(220/251)), ((272209/500000),(220/251)), ((173129/500000),(110777/200000)), ((43301/200000),(413333/1000000)), ((30803/200000),(415931/1000000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((31/251),(544641/1000000)), ((31/251),(61601/125000)), ((840857/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(452989/1000000)⟩, ⟨0,11,false,(544641/1000000)⟩, ⟨1,12,false,(522993/1000000)⟩, ⟨2,12,false,(61601/125000)⟩, ⟨3,4,true,(724729/1000000)⟩, ⟨3,5,true,(272209/500000)⟩, ⟨4,8,false,(415931/1000000)⟩, ⟨5,1,true,(26241/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124783/1000000),(470329/1000000)), ((26241/200000),(5949/12500)), ((724729/1000000),(876283/1000000)), ((462631/1000000),(220/251)), ((724729/1000000),(876283/1000000)), ((272209/500000),(220/251)), ((173129/500000),(548491/1000000)), ((43301/200000),(413333/1000000)), ((30803/200000),(415931/1000000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((124783/1000000),(269323/500000)), ((31/251),(61601/125000)), ((840857/1000000),1)]
def cutGroup1 : List Cut := [⟨5,6,false,(548491/1000000)⟩, ⟨6,2,true,(724729/1000000)⟩, ⟨7,0,true,(124783/1000000)⟩, ⟨8,11,true,(124783/1000000)⟩, ⟨9,2,false,(876283/1000000)⟩, ⟨9,3,true,(462631/1000000)⟩, ⟨9,11,false,(269323/500000)⟩, ⟨10,4,false,(876283/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124819/1000000),(235083/500000)), ((26241/200000),(5949/12500)), ((724729/1000000),(876283/1000000)), ((462631/1000000),(876283/1000000)), ((724729/1000000),(876283/1000000)), ((272209/500000),(438229/500000)), ((347373/1000000),(548491/1000000)), ((43301/200000),(81887/200000)), ((30803/200000),(415931/1000000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((124783/1000000),(269323/500000)), ((123723/1000000),(61601/125000)), ((840857/1000000),1)]
def cutGroup2 : List Cut := [⟨11,3,false,(438229/500000)⟩, ⟨12,5,false,(438229/500000)⟩, ⟨13,12,true,(123723/1000000)⟩, ⟨14,3,false,(876283/1000000)⟩, ⟨15,6,true,(347373/1000000)⟩, ⟨16,0,false,(235083/500000)⟩, ⟨17,7,false,(81887/200000)⟩, ⟨18,0,true,(124819/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124819/1000000),(466029/1000000)), ((26241/200000),(5949/12500)), ((724729/1000000),(438121/500000)), ((462667/1000000),(876283/1000000)), ((724739/1000000),(876283/1000000)), ((108941/200000),(438229/500000)), ((347373/1000000),(548491/1000000)), ((43301/200000),(81887/200000)), ((30803/200000),(415931/1000000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((124819/1000000),(269323/500000)), ((123723/1000000),(123149/250000)), ((211651/250000),1)]
def cutGroup3 : List Cut := [⟨19,13,true,(211651/250000)⟩, ⟨20,0,false,(466029/1000000)⟩, ⟨21,11,true,(124819/1000000)⟩, ⟨2,12,false,(123149/250000)⟩, ⟨3,4,true,(724739/1000000)⟩, ⟨3,5,true,(108941/200000)⟩, ⟨22,2,false,(438121/500000)⟩, ⟨22,3,true,(462667/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124819/1000000),(466029/1000000)), ((26241/200000),(118917/250000)), ((724729/1000000),(438121/500000)), ((462667/1000000),(876283/1000000)), ((724739/1000000),(876283/1000000)), ((108941/200000),(438211/500000)), ((347373/1000000),(548491/1000000)), ((217819/1000000),(81887/200000)), ((4817/31250),(412171/1000000)), ((115879/250000),(783401/1000000)), ((870069/1000000),1), ((124819/1000000),(107687/200000)), ((123723/1000000),(123149/250000)), ((211651/250000),1)]
def cutGroup4 : List Cut := [⟨22,10,true,(870069/1000000)⟩, ⟨22,11,false,(107687/200000)⟩, ⟨23,5,false,(438211/500000)⟩, ⟨24,1,false,(118917/250000)⟩, ⟨4,8,false,(412171/1000000)⟩, ⟨25,9,false,(783401/1000000)⟩, ⟨26,7,true,(217819/1000000)⟩, ⟨27,8,true,(4817/31250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63001/500000),(466029/1000000)), ((138159/1000000),(118917/250000)), ((724739/1000000),(876047/1000000)), ((463863/1000000),(876283/1000000)), ((724739/1000000),(438121/500000)), ((108941/200000),(438211/500000)), ((347373/1000000),(273347/500000)), ((217819/1000000),(81887/200000)), ((4817/31250),(412171/1000000)), ((115879/250000),(783401/1000000)), ((870069/1000000),1), ((63001/500000),(107687/200000)), ((123723/1000000),(123149/250000)), ((211651/250000),1)]
def cutGroup5 : List Cut := [⟨5,1,true,(138159/1000000)⟩, ⟨5,6,false,(273347/500000)⟩, ⟨6,2,true,(724739/1000000)⟩, ⟨6,4,false,(438121/500000)⟩, ⟨7,0,true,(63001/500000)⟩, ⟨8,11,true,(63001/500000)⟩, ⟨9,2,false,(876047/1000000)⟩, ⟨9,3,true,(463863/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25207/200000),(466029/1000000)), ((138159/1000000),(118917/250000)), ((724739/1000000),(876047/1000000)), ((463863/1000000),(876047/1000000)), ((724739/1000000),(876047/1000000)), ((108941/200000),(27387/31250)), ((349307/1000000),(273347/500000)), ((217819/1000000),(81887/200000)), ((4817/31250),(412171/1000000)), ((46483/100000),(783401/1000000)), ((870069/1000000),1), ((63001/500000),(269211/500000)), ((3873/31250),(123149/250000)), ((211651/250000),1)]
def cutGroup6 : List Cut := [⟨9,11,false,(269211/500000)⟩, ⟨10,4,false,(876047/1000000)⟩, ⟨12,5,false,(27387/31250)⟩, ⟨13,12,true,(3873/31250)⟩, ⟨28,9,true,(46483/100000)⟩, ⟨14,3,false,(876047/1000000)⟩, ⟨15,6,true,(349307/1000000)⟩, ⟨18,0,true,(25207/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25207/200000),(464703/1000000)), ((138159/1000000),(118917/250000)), ((724739/1000000),(438001/500000)), ((57987/125000),(876047/1000000)), ((181199/250000),(876047/1000000)), ((545313/1000000),(27387/31250)), ((349307/1000000),(273347/500000)), ((217819/1000000),(81887/200000)), ((4817/31250),(412171/1000000)), ((46483/100000),(783401/1000000)), ((870069/1000000),1), ((25207/200000),(269211/500000)), ((3873/31250),(12309/25000)), ((847361/1000000),1)]
def cutGroup7 : List Cut := [⟨19,13,true,(847361/1000000)⟩, ⟨20,0,false,(464703/1000000)⟩, ⟨21,11,true,(25207/200000)⟩, ⟨2,12,false,(12309/25000)⟩, ⟨3,4,true,(181199/250000)⟩, ⟨3,5,true,(545313/1000000)⟩, ⟨22,2,false,(438001/500000)⟩, ⟨22,3,true,(57987/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25207/200000),(464703/1000000)), ((138159/1000000),(23769/50000)), ((724739/1000000),(438001/500000)), ((57987/125000),(876047/1000000)), ((181199/250000),(876047/1000000)), ((545313/1000000),(876349/1000000)), ((349307/1000000),(273347/500000)), ((43807/200000),(81887/200000)), ((30891/200000),(205319/500000)), ((46483/100000),(783303/1000000)), ((435249/500000),1), ((25207/200000),(269093/500000)), ((3873/31250),(12309/25000)), ((847361/1000000),1)]
def cutGroup8 : List Cut := [⟨22,10,true,(435249/500000)⟩, ⟨22,11,false,(269093/500000)⟩, ⟨23,5,false,(876349/1000000)⟩, ⟨24,1,false,(23769/50000)⟩, ⟨4,8,false,(205319/500000)⟩, ⟨25,9,false,(783303/1000000)⟩, ⟨26,7,true,(43807/200000)⟩, ⟨27,8,true,(30891/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((126633/1000000),(464703/1000000)), ((141597/1000000),(23769/50000)), ((181199/250000),(13686/15625)), ((116141/250000),(876047/1000000)), ((181199/250000),(438001/500000)), ((545313/1000000),(876349/1000000)), ((349307/1000000),(136607/250000)), ((43807/200000),(81887/200000)), ((30891/200000),(205319/500000)), ((46483/100000),(783303/1000000)), ((435249/500000),1), ((126633/1000000),(269093/500000)), ((3873/31250),(12309/25000)), ((847361/1000000),1)]
def cutGroup9 : List Cut := [⟨5,1,true,(141597/1000000)⟩, ⟨5,6,false,(136607/250000)⟩, ⟨6,2,true,(181199/250000)⟩, ⟨6,4,false,(438001/500000)⟩, ⟨7,0,true,(126633/1000000)⟩, ⟨8,11,true,(126633/1000000)⟩, ⟨9,2,false,(13686/15625)⟩, ⟨9,3,true,(116141/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨9,11,false,(134529/250000)⟩, ⟨10,4,false,(13686/15625)⟩, ⟨12,5,false,(35053/40000)⟩, ⟨13,12,true,(2481/20000)⟩, ⟨28,9,true,(233023/500000)⟩, ⟨14,3,false,(13686/15625)⟩, ⟨15,6,true,(349643/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  exact coordinate_bounds p hbox hs hstate32


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-72749102893/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-14094638423/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((724427217/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-82200598237/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-1378280577/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((58191207861/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-96170818557/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-2787/15625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-157079/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-22938621357/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-50402921611/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1674794423/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-73978897997/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-88338869983/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-1404333479/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb19 := (Bracket.fact (2,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨169, false, (102274986029/250000000000)⟩, ⟨369, false, (11056285999/25000000000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨134, false, (219004965221/250000000000)⟩, ⟨259, false, (375927/500000)⟩, ⟨257, false, (158664162693/250000000000)⟩, ⟨256, false, (14486277197/50000000000)⟩, ⟨125, false, (8263691943/10000000000)⟩, ⟨124, false, (876265387663/1000000000000)⟩, ⟨239, false, (734307/1000000)⟩, ⟨236, false, (60130197309/200000000000)⟩, ⟨123, false, (25739663271/40000000000)⟩, ⟨89, false, (873367/1000000)⟩, ⟨69, false, (14555303593/31250000000)⟩, ⟨68, false, (141401/500000)⟩, ⟨18, false, (187423/250000)⟩, ⟨15, false, (1282535589/1953125000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨36, false, (79225804983/250000000000)⟩, ⟨13, false, (1282535589/1953125000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12888681261/15625000000)⟩, ⟨23, false, (341234665821/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30995034779/250000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181199/250000)⟩, ⟨349, true, (8854213921/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7415384811/15625000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (678904009/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (2736318739/15625000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨35, true, (181199/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (102274986029/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((102274986029/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (11056285999/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((11056285999/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (83344058841/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((83344058841/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (526261/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((526261/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (13686/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((13686/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (219004965221/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((219004965221/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (375927/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((375927/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,7) true (158664162693/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
              [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((158664162693/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) true (14486277197/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
              [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((14486277197/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (8263691943/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((8263691943/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (876265387663/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((876265387663/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (734307/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((734307/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (60130197309/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((60130197309/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (25739663271/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((25739663271/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (873367/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((873367/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (14555303593/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((14555303593/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (141401/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((141401/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (187423/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((187423/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (1282535589/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((1282535589/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (103416834081/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((103416834081/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (79225804983/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((79225804983/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (1282535589/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((1282535589/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (13686/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((13686/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (12888681261/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12888681261/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (341234665821/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((341234665821/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (30995034779/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-30995034779/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (181199/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-181199/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (8854213921/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-8854213921/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (7415384811/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-7415384811/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (1939/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-1939/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (678904009/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-678904009/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (2736318739/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2736318739/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (54203083407/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-54203083407/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (181199/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-181199/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(-1,[125, 267]), (-1,[256, 127]), (1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [[(-1,[135, 267]), (-1,[157, 236]), (-1,[137, 256]), (1,[357, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (1,[567, 123]), (-1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 51, 48], ⟨156, false, (64037/100000)⟩⟩, ⟨.polynomial 1, [5, 39, 31], ⟨357, false, (43119/62500)⟩⟩, ⟨.polynomial 2, [73, 63, 72, 64, 16], ⟨36, true, (10853/100000)⟩⟩, ⟨.polynomial 3, [58, 51, 57, 54, 12], ⟨246, true, (48831/500000)⟩⟩, ⟨.polynomial 4, [56, 50, 55, 51, 11], ⟨126, true, (115323/1000000)⟩⟩, ⟨.polynomial 5, [77, 47, 76, 49, 28], ⟨358, true, (3921/40000)⟩⟩, ⟨.polynomial 6, [77, 47, 76, 48, 29], ⟨389, true, (2887/25000)⟩⟩, ⟨.polynomial 7, [79, 46, 4, 47, 28], ⟨356, true, (222441/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (222441/1000000)⟩, ⟨389, true, (2887/25000)⟩, ⟨358, true, (3921/40000)⟩, ⟨126, true, (115323/1000000)⟩, ⟨246, true, (48831/500000)⟩, ⟨36, true, (10853/100000)⟩, ⟨357, false, (43119/62500)⟩, ⟨156, false, (64037/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [5, 45, 78, 47, 29], ⟨369, true, (361/2500)⟩⟩, ⟨.polynomial 9, [49, 44, 3, 48, 12], ⟨138, true, (145407/1000000)⟩⟩, ⟨.polynomial 10, [62, 38, 5, 40, 9], ⟨127, true, (3673/31250)⟩⟩, ⟨.polynomial 11, [51, 38, 50, 40, 10], ⟨139, true, (329289/1000000)⟩⟩, ⟨.polynomial 12, [9, 39, 73, 51, 13], ⟨16, true, (127137/1000000)⟩⟩, ⟨.polynomial 13, [83, 38, 73, 4, 28], ⟨379, true, (83701/500000)⟩⟩, ⟨.polynomial 14, [75, 7, 73, 5, 33], ⟨689, true, (160071/1000000)⟩⟩, ⟨.polynomial 15, [75, 0, 74, 40, 30], ⟨789, true, (170531/1000000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (170531/1000000)⟩, ⟨689, true, (160071/1000000)⟩, ⟨379, true, (83701/500000)⟩, ⟨16, true, (127137/1000000)⟩, ⟨139, true, (329289/1000000)⟩, ⟨127, true, (3673/31250)⟩, ⟨138, true, (145407/1000000)⟩, ⟨369, true, (361/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 3, 50, 89, 68, 84, 26], ⟨56, true, (11203/100000)⟩⟩, ⟨.polynomial 17, [56, 76, 44, 88, 5, 79, 34], ⟨369, true, (167283/1000000)⟩⟩, ⟨.polynomial 18, [58, 64, 48, 76, 56, 69, 16], ⟨126, true, (15347/125000)⟩⟩, ⟨.polynomial 19, [87, 9, 81, 62, 86, 58, 40], ⟨468, true, (3183/25000)⟩⟩, ⟨.polynomial 20, [16, 58, 66, 63, 73, 59, 33], ⟨467, true, (4921/40000)⟩⟩, ⟨.polynomial 21, [72, 59, 67, 61, 71, 60, 34], ⟨567, true, (158513/1000000)⟩⟩, ⟨.polynomial 22, [73, 10, 67, 62, 71, 61, 35], ⟨569, true, (96331/500000)⟩⟩, ⟨.polynomial 23, [94, 48, 16, 86, 82, 59, 42], ⟨678, true, (51589/500000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (51589/500000)⟩, ⟨569, true, (96331/500000)⟩, ⟨567, true, (158513/1000000)⟩, ⟨467, true, (4921/40000)⟩, ⟨468, true, (3183/25000)⟩, ⟨126, true, (15347/125000)⟩, ⟨369, true, (167283/1000000)⟩, ⟨56, true, (11203/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 11, 63], ⟨13, true, (328667/1000000)⟩⟩, ⟨.polynomial 25, [44, 85, 11], ⟨37, false, (566933/1000000)⟩⟩, ⟨.polynomial 26, [94, 88, 6], ⟨48, true, (7833/25000)⟩⟩, ⟨.polynomial 27, [23, 73, 6], ⟨247, true, (313687/1000000)⟩⟩, ⟨.polynomial 28, [79, 74, 6], ⟨257, true, (344513/1000000)⟩⟩, ⟨.polynomial 29, [80, 74, 6], ⟨259, true, (189331/500000)⟩⟩, ⟨.polynomial 30, [61, 9, 58], ⟨146, true, (12361/40000)⟩⟩, ⟨.polynomial 31, [61, 9, 59], ⟨156, true, (344513/1000000)⟩⟩]
def state3 : List Endpoint := [⟨156, true, (344513/1000000)⟩, ⟨146, true, (12361/40000)⟩, ⟨259, true, (189331/500000)⟩, ⟨257, true, (344513/1000000)⟩, ⟨247, true, (313687/1000000)⟩, ⟨48, true, (7833/25000)⟩, ⟨37, false, (566933/1000000)⟩, ⟨13, true, (328667/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 24, 15, 29, 5, 74, 65], ⟨468, true, (148951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [54, 72, 20, 30, 102, 77, 67], ⟨456, true, (26249/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [8, 70, 97, 31, 93, 27, 18], ⟨689, true, (220919/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 65, 100, 101, 103, 1, 4], ⟨467, true, (129011/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,3, true⟩, [51, 61, 96, 99, 56, 55], ⟨37, false, (17507/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [52, 62, 97, 100, 53, 51], ⟨78, false, (116213/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, true⟩, [53, 63, 98, 101, 62, 50, 49], ⟨237, false, (113847/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [54, 64, 99, 102, 109, 21], ⟨379, true, (171971/1000000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (171971/1000000)⟩, ⟨237, false, (113847/200000)⟩, ⟨78, false, (116213/200000)⟩, ⟨37, false, (17507/31250)⟩, ⟨467, true, (129011/1000000)⟩, ⟨689, true, (220919/1000000)⟩, ⟨456, true, (26249/200000)⟩, ⟨468, true, (148951/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨379, true, (171971/1000000)⟩, ⟨237, false, (113847/200000)⟩, ⟨78, false, (116213/200000)⟩, ⟨37, false, (17507/31250)⟩, ⟨467, true, (129011/1000000)⟩, ⟨689, true, (220919/1000000)⟩, ⟨456, true, (26249/200000)⟩, ⟨468, true, (148951/1000000)⟩, ⟨156, true, (344513/1000000)⟩, ⟨146, true, (12361/40000)⟩, ⟨259, true, (189331/500000)⟩, ⟨257, true, (344513/1000000)⟩, ⟨247, true, (313687/1000000)⟩, ⟨13, true, (328667/1000000)⟩, ⟨678, true, (51589/500000)⟩, ⟨567, true, (158513/1000000)⟩, ⟨126, true, (15347/125000)⟩, ⟨127, true, (3673/31250)⟩, ⟨138, true, (145407/1000000)⟩, ⟨389, true, (2887/25000)⟩, ⟨358, true, (3921/40000)⟩, ⟨246, true, (48831/500000)⟩, ⟨36, true, (10853/100000)⟩, ⟨169, false, (102274986029/250000000000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨134, false, (219004965221/250000000000)⟩, ⟨259, false, (375927/500000)⟩, ⟨256, false, (14486277197/50000000000)⟩, ⟨125, false, (8263691943/10000000000)⟩, ⟨124, false, (876265387663/1000000000000)⟩, ⟨123, false, (25739663271/40000000000)⟩, ⟨89, false, (873367/1000000)⟩, ⟨69, false, (14555303593/31250000000)⟩, ⟨18, false, (187423/250000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨13, false, (1282535589/1953125000)⟩, ⟨35, false, (13686/15625)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30995034779/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181199/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7415384811/15625000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (678904009/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (2736318739/15625000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨35, true, (181199/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 21, 29, 30, 33, 34, 36, 37, 40, 42, 43, 44, 45, 46, 48, 49, 50, 53, 54, 55, 57, 59, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 82, 83, 84, 85, 86, 91, 92, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 14, 66, 67, 77, 63, 62], ⟨236, true, (122769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 50, 58, 0, 77, 14, 70], ⟨16, true, (65751/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [33, 11, 18, 23, 12, 48, 45], ⟨569, true, (193741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [34, 48, 20, 15, 64, 33], ⟨257, false, (60451/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [34, 12, 20, 62, 65, 64], ⟨246, true, (25981/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [35, 13, 21, 63, 67, 25, 23], ⟨368, true, (24911/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [36, 14, 22, 64, 37, 54], ⟨146, false, (629041/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,1, true⟩, [3, 22, 64, 65, 66, 24], ⟨126, true, (124849/1000000)⟩⟩]
def state5 : List Endpoint := [⟨126, true, (124849/1000000)⟩, ⟨146, false, (629041/1000000)⟩, ⟨368, true, (24911/250000)⟩, ⟨246, true, (25981/250000)⟩, ⟨257, false, (60451/100000)⟩, ⟨569, true, (193741/1000000)⟩, ⟨16, true, (65751/500000)⟩, ⟨236, true, (122769/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [36, 5, 64, 66, 38, 51], ⟨156, false, (9538/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [2, 51, 13, 54, 70, 39, 38], ⟨257, false, (599161/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [3, 52, 14, 55, 65, 36, 35], ⟨357, false, (42273/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [2, 53, 26, 55, 70, 3], ⟨127, true, (7797/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [35, 51, 52, 54, 10, 77], ⟨67, true, (46659/500000)⟩⟩, ⟨.polynomial 32, [27, 52], ⟨89, true, (175757/250000)⟩⟩, ⟨.polynomial 33, [36, 12, 65], ⟨13, true, (41629/125000)⟩⟩, ⟨.polynomial 34, [85, 81, 22], ⟨48, true, (334951/1000000)⟩⟩]
def state6 : List Endpoint := [⟨48, true, (334951/1000000)⟩, ⟨13, true, (41629/125000)⟩, ⟨89, true, (175757/250000)⟩, ⟨67, true, (46659/500000)⟩, ⟨127, true, (7797/62500)⟩, ⟨357, false, (42273/62500)⟩, ⟨257, false, (599161/1000000)⟩, ⟨156, false, (9538/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [3, 80, 55], ⟨69, true, (139659/500000)⟩⟩, ⟨.polynomial 36, [16, 74, 66], ⟨237, true, (308769/1000000)⟩⟩, ⟨.polynomial 37, [13, 75, 22], ⟨247, true, (65187/200000)⟩⟩, ⟨.polynomial 38, [77, 75, 16], ⟨259, true, (379741/1000000)⟩⟩, ⟨.polynomial 39, [70, 20, 60], ⟨139, true, (357971/1000000)⟩⟩, ⟨.polynomial 2, [94, 4, 93, 87, 54], ⟨36, true, (10857/100000)⟩⟩, ⟨.polynomial 3, [83, 14, 82, 80, 52], ⟨246, true, (2609/25000)⟩⟩, ⟨.polynomial 4, [82, 80, 81, 11, 13], ⟨126, true, (31771/250000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (31771/250000)⟩, ⟨246, true, (2609/25000)⟩, ⟨36, true, (10857/100000)⟩, ⟨139, true, (357971/1000000)⟩, ⟨259, true, (379741/1000000)⟩, ⟨247, true, (65187/200000)⟩, ⟨237, true, (308769/1000000)⟩, ⟨69, true, (139659/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 7, [98, 75, 2, 76, 61], ⟨356, true, (44497/200000)⟩⟩, ⟨.polynomial 9, [77, 19, 45, 76, 50], ⟨138, true, (77279/500000)⟩⟩, ⟨.polynomial 15, [90, 31, 12, 65, 60], ⟨789, true, (46121/250000)⟩⟩, ⟨.polynomial 17, [78, 13, 68, 100, 6, 93, 62], ⟨369, true, (171961/1000000)⟩⟩, ⟨.polynomial 40, [79, 14, 22, 96, 2, 11, 64], ⟨168, true, (17801/125000)⟩⟩, ⟨.polynomial 41, [100, 5, 35, 105, 99, 88, 60], ⟨56, true, (112983/1000000)⟩⟩, ⟨.polynomial 18, [82, 87, 74, 29, 80, 88, 19], ⟨126, true, (64663/500000)⟩⟩, ⟨.polynomial 42, [70, 16, 95, 82, 14, 81, 55], ⟨67, true, (98383/1000000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (98383/1000000)⟩, ⟨126, true, (64663/500000)⟩, ⟨56, true, (112983/1000000)⟩, ⟨168, true, (17801/125000)⟩, ⟨369, true, (171961/1000000)⟩, ⟨789, true, (46121/250000)⟩, ⟨138, true, (77279/500000)⟩, ⟨356, true, (44497/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨67, true, (98383/1000000)⟩, ⟨126, true, (64663/500000)⟩, ⟨56, true, (112983/1000000)⟩, ⟨168, true, (17801/125000)⟩, ⟨369, true, (171961/1000000)⟩, ⟨789, true, (46121/250000)⟩, ⟨138, true, (77279/500000)⟩, ⟨356, true, (44497/200000)⟩, ⟨246, true, (2609/25000)⟩, ⟨36, true, (10857/100000)⟩, ⟨139, true, (357971/1000000)⟩, ⟨259, true, (379741/1000000)⟩, ⟨247, true, (65187/200000)⟩, ⟨237, true, (308769/1000000)⟩, ⟨48, true, (334951/1000000)⟩, ⟨89, true, (175757/250000)⟩, ⟨16, true, (65751/500000)⟩, ⟨237, false, (113847/200000)⟩, ⟨78, false, (116213/200000)⟩, ⟨37, false, (17507/31250)⟩, ⟨257, true, (344513/1000000)⟩, ⟨389, true, (2887/25000)⟩, ⟨358, true, (3921/40000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨134, false, (219004965221/250000000000)⟩, ⟨125, false, (8263691943/10000000000)⟩, ⟨124, false, (876265387663/1000000000000)⟩, ⟨123, false, (25739663271/40000000000)⟩, ⟨89, false, (873367/1000000)⟩, ⟨69, false, (14555303593/31250000000)⟩, ⟨18, false, (187423/250000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨13, false, (1282535589/1953125000)⟩, ⟨35, false, (13686/15625)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30995034779/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181199/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7415384811/15625000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (678904009/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (2736318739/15625000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨35, true, (181199/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 30, 33, 34, 35, 43, 51, 52, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [8, 46, 53, 50, 12, 47, 29], ⟨467, true, (16347/125000)⟩⟩, ⟨.polynomial 21, [55, 47, 54, 49, 21, 48, 30], ⟨567, true, (167981/1000000)⟩⟩, ⟨.polynomial 22, [56, 12, 54, 50, 13, 49, 31], ⟨569, true, (211367/1000000)⟩⟩, ⟨.polynomial 23, [69, 39, 24, 3, 18, 48, 36], ⟨678, true, (20989/200000)⟩⟩, ⟨.polynomial 24, [13, 20, 51], ⟨13, true, (20817/62500)⟩⟩, ⟨.polynomial 43, [5, 64, 41], ⟨69, true, (284383/1000000)⟩⟩, ⟨.polynomial 44, [66, 0, 36], ⟨689, false, (30999/62500)⟩⟩, ⟨.polynomial 28, [61, 60, 5], ⟨257, true, (353981/1000000)⟩⟩]
def state9 : List Endpoint := [⟨257, true, (353981/1000000)⟩, ⟨689, false, (30999/62500)⟩, ⟨69, true, (284383/1000000)⟩, ⟨13, true, (20817/62500)⟩, ⟨678, true, (20989/200000)⟩, ⟨569, true, (211367/1000000)⟩, ⟨567, true, (167981/1000000)⟩, ⟨467, true, (16347/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [62, 60, 5], ⟨259, true, (397367/1000000)⟩⟩, ⟨.polynomial 31, [50, 7, 48], ⟨156, true, (353981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [45, 17, 12, 19, 24, 59, 53], ⟨468, true, (154457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [45, 58, 27, 20, 75, 62, 55], ⟨456, true, (65623/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [31, 57, 12, 21, 27, 33, 17], ⟨689, true, (56597/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [44, 49, 72, 13, 78, 17], ⟨379, true, (34581/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [32, 10, 74, 14, 84, 27, 72], ⟨236, true, (63767/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [45, 2, 9, 75, 81, 80], ⟨36, true, (109199/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (109199/1000000)⟩, ⟨236, true, (63767/500000)⟩, ⟨379, true, (34581/200000)⟩, ⟨689, true, (56597/250000)⟩, ⟨456, true, (65623/500000)⟩, ⟨468, true, (154457/1000000)⟩, ⟨156, true, (353981/1000000)⟩, ⟨259, true, (397367/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [33, 61, 69, 1, 85, 11, 78], ⟨16, true, (66111/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [44, 7, 18, 71, 74, 73], ⟨246, true, (52651/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [45, 8, 19, 72, 76, 40, 24], ⟨368, true, (50357/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [46, 9, 20, 73, 47, 63], ⟨146, false, (621113/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 59, 19, 62, 71, 45, 44], ⟨357, false, (673821/1000000)⟩⟩, ⟨.polynomial 32, [17, 57], ⟨89, true, (140959/200000)⟩⟩, ⟨.polynomial 33, [6, 5, 69], ⟨13, true, (334421/1000000)⟩⟩, ⟨.polynomial 34, [86, 83, 12], ⟨48, true, (340457/1000000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (340457/1000000)⟩, ⟨13, true, (334421/1000000)⟩, ⟨89, true, (140959/200000)⟩, ⟨357, false, (673821/1000000)⟩, ⟨146, false, (621113/1000000)⟩, ⟨368, true, (50357/500000)⟩, ⟨246, true, (52651/500000)⟩, ⟨16, true, (66111/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 36, [9, 77, 69], ⟨237, true, (156767/500000)⟩⟩, ⟨.polynomial 37, [7, 78, 24], ⟨247, true, (164539/500000)⟩⟩, ⟨.polynomial 39, [72, 12, 63], ⟨139, true, (71781/200000)⟩⟩, ⟨.polynomial 7, [94, 74, 11, 75, 61], ⟨356, true, (11159/50000)⟩⟩, ⟨.polynomial 45, [79, 34, 77, 76, 54], ⟨358, true, (2471/25000)⟩⟩, ⟨.polynomial 9, [77, 10, 0, 76, 53], ⟨138, true, (6247/40000)⟩⟩, ⟨.polynomial 46, [90, 68, 24, 33, 23], ⟨16, true, (66983/500000)⟩⟩, ⟨.polynomial 15, [90, 18, 9, 67, 62], ⟨789, true, (23241/125000)⟩⟩]
def state12 : List Endpoint := [⟨789, true, (23241/125000)⟩, ⟨16, true, (66983/500000)⟩, ⟨138, true, (6247/40000)⟩, ⟨358, true, (2471/25000)⟩, ⟨356, true, (11159/50000)⟩, ⟨139, true, (71781/200000)⟩, ⟨247, true, (164539/500000)⟩, ⟨237, true, (156767/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨789, true, (23241/125000)⟩, ⟨16, true, (66983/500000)⟩, ⟨138, true, (6247/40000)⟩, ⟨358, true, (2471/25000)⟩, ⟨356, true, (11159/50000)⟩, ⟨139, true, (71781/200000)⟩, ⟨247, true, (164539/500000)⟩, ⟨237, true, (156767/500000)⟩, ⟨48, true, (340457/1000000)⟩, ⟨13, true, (334421/1000000)⟩, ⟨89, true, (140959/200000)⟩, ⟨357, false, (673821/1000000)⟩, ⟨368, true, (50357/500000)⟩, ⟨246, true, (52651/500000)⟩, ⟨36, true, (109199/1000000)⟩, ⟨236, true, (63767/500000)⟩, ⟨379, true, (34581/200000)⟩, ⟨456, true, (65623/500000)⟩, ⟨259, true, (397367/1000000)⟩, ⟨257, true, (353981/1000000)⟩, ⟨69, true, (284383/1000000)⟩, ⟨126, true, (64663/500000)⟩, ⟨37, false, (17507/31250)⟩, ⟨389, true, (2887/25000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨134, false, (219004965221/250000000000)⟩, ⟨125, false, (8263691943/10000000000)⟩, ⟨124, false, (876265387663/1000000000000)⟩, ⟨123, false, (25739663271/40000000000)⟩, ⟨89, false, (873367/1000000)⟩, ⟨69, false, (14555303593/31250000000)⟩, ⟨18, false, (187423/250000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨13, false, (1282535589/1953125000)⟩, ⟨35, false, (13686/15625)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30995034779/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181199/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7415384811/15625000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (678904009/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (2736318739/15625000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨35, true, (181199/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 23, 24, 26, 33, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [48, 10, 39, 66, 5, 61, 33], ⟨369, true, (21537/125000)⟩⟩, ⟨.polynomial 40, [49, 11, 13, 63, 3, 21, 35], ⟨168, true, (144229/1000000)⟩⟩, ⟨.polynomial 41, [66, 23, 19, 71, 65, 58, 31], ⟨56, true, (113431/1000000)⟩⟩, ⟨.polynomial 18, [52, 57, 45, 18, 50, 58, 14], ⟨126, true, (130473/1000000)⟩⟩, ⟨.polynomial 42, [41, 13, 64, 52, 24, 51, 28], ⟨67, true, (99283/1000000)⟩⟩, ⟨.polynomial 20, [18, 52, 59, 56, 11, 53, 35], ⟨467, true, (131367/1000000)⟩⟩, ⟨.polynomial 21, [61, 53, 60, 55, 25, 54, 36], ⟨567, true, (169349/1000000)⟩⟩, ⟨.polynomial 22, [62, 12, 60, 56, 25, 55, 37], ⟨569, true, (214049/1000000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (214049/1000000)⟩, ⟨567, true, (169349/1000000)⟩, ⟨467, true, (131367/1000000)⟩, ⟨67, true, (99283/1000000)⟩, ⟨126, true, (130473/1000000)⟩, ⟨56, true, (113431/1000000)⟩, ⟨168, true, (144229/1000000)⟩, ⟨369, true, (21537/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [74, 45, 31, 3, 18, 54, 42], ⟨678, true, (105269/1000000)⟩⟩, ⟨.polynomial 47, [23, 4, 55], ⟨37, true, (150741/500000)⟩⟩, ⟨.polynomial 43, [5, 70, 47], ⟨69, true, (285283/1000000)⟩⟩, ⟨.polynomial 44, [72, 0, 42], ⟨689, false, (123771/250000)⟩⟩, ⟨.polynomial 28, [67, 66, 5], ⟨257, true, (355349/1000000)⟩⟩, ⟨.polynomial 29, [68, 66, 5], ⟨259, true, (400049/1000000)⟩⟩, ⟨.polynomial 31, [56, 7, 54], ⟨156, true, (355349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 19, 12, 29, 23, 65, 59], ⟨468, true, (156051/1000000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (156051/1000000)⟩, ⟨156, true, (355349/1000000)⟩, ⟨259, true, (400049/1000000)⟩, ⟨257, true, (355349/1000000)⟩, ⟨689, false, (123771/250000)⟩, ⟨69, true, (285283/1000000)⟩, ⟨37, true, (150741/500000)⟩, ⟨678, true, (105269/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [38, 62, 11, 30, 26, 39, 16], ⟨689, true, (1419/6250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [51, 33, 77, 7, 83, 48], ⟨78, false, (290241/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [50, 55, 78, 13, 83, 17], ⟨379, true, (43243/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 10, 80, 14, 89, 26, 78], ⟨236, true, (32083/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [51, 3, 9, 81, 86, 85], ⟨36, true, (10931/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [49, 6, 17, 76, 79, 78], ⟨246, true, (105543/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [50, 7, 18, 77, 81, 25, 24], ⟨368, true, (101031/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [51, 8, 19, 78, 52, 68], ⟨146, false, (24789/40000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (24789/40000)⟩, ⟨368, true, (101031/1000000)⟩, ⟨246, true, (105543/1000000)⟩, ⟨36, true, (10931/100000)⟩, ⟨236, true, (32083/250000)⟩, ⟨379, true, (43243/250000)⟩, ⟨78, false, (290241/500000)⟩, ⟨689, true, (1419/6250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 64, 18, 67, 76, 50, 49], ⟨357, false, (84171/125000)⟩⟩, ⟨.polynomial 32, [16, 62], ⟨89, true, (705119/1000000)⟩⟩, ⟨.polynomial 33, [5, 27, 74], ⟨13, true, (84069/250000)⟩⟩, ⟨.polynomial 34, [90, 88, 11], ⟨48, true, (342051/1000000)⟩⟩, ⟨.polynomial 36, [8, 82, 74], ⟨237, true, (78583/250000)⟩⟩, ⟨.polynomial 37, [7, 83, 23], ⟨247, true, (32991/100000)⟩⟩, ⟨.polynomial 39, [77, 11, 68], ⟨139, true, (89743/250000)⟩⟩, ⟨.polynomial 7, [98, 79, 10, 80, 66], ⟨356, true, (111651/500000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (111651/500000)⟩, ⟨139, true, (89743/250000)⟩, ⟨247, true, (32991/100000)⟩, ⟨237, true, (78583/250000)⟩, ⟨48, true, (342051/1000000)⟩, ⟨13, true, (84069/250000)⟩, ⟨89, true, (705119/1000000)⟩, ⟨357, false, (84171/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨356, true, (111651/500000)⟩, ⟨139, true, (89743/250000)⟩, ⟨247, true, (32991/100000)⟩, ⟨237, true, (78583/250000)⟩, ⟨48, true, (342051/1000000)⟩, ⟨13, true, (84069/250000)⟩, ⟨89, true, (705119/1000000)⟩, ⟨357, false, (84171/125000)⟩, ⟨368, true, (101031/1000000)⟩, ⟨246, true, (105543/1000000)⟩, ⟨36, true, (10931/100000)⟩, ⟨236, true, (32083/250000)⟩, ⟨379, true, (43243/250000)⟩, ⟨689, true, (1419/6250)⟩, ⟨259, true, (400049/1000000)⟩, ⟨257, true, (355349/1000000)⟩, ⟨689, false, (123771/250000)⟩, ⟨69, true, (285283/1000000)⟩, ⟨168, true, (144229/1000000)⟩, ⟨138, true, (6247/40000)⟩, ⟨37, false, (17507/31250)⟩, ⟨389, true, (2887/25000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨134, false, (219004965221/250000000000)⟩, ⟨125, false, (8263691943/10000000000)⟩, ⟨124, false, (876265387663/1000000000000)⟩, ⟨123, false, (25739663271/40000000000)⟩, ⟨89, false, (873367/1000000)⟩, ⟨69, false, (14555303593/31250000000)⟩, ⟨18, false, (187423/250000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨13, false, (1282535589/1953125000)⟩, ⟨35, false, (13686/15625)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30995034779/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181199/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7415384811/15625000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (678904009/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨35, true, (181199/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 30, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [50, 19, 48, 47, 25], ⟨358, true, (99069/1000000)⟩⟩, ⟨.polynomial 9, [48, 9, 0, 47, 24], ⟨138, true, (39163/250000)⟩⟩, ⟨.polynomial 46, [61, 39, 19, 20, 18], ⟨16, true, (67759/500000)⟩⟩, ⟨.polynomial 15, [61, 16, 9, 38, 33], ⟨789, true, (186123/1000000)⟩⟩, ⟨.polynomial 16, [60, 1, 47, 69, 58, 65, 31], ⟨56, true, (28423/250000)⟩⟩, ⟨.polynomial 17, [51, 11, 42, 68, 6, 64, 36], ⟨369, true, (34469/200000)⟩⟩, ⟨.polynomial 40, [52, 12, 14, 66, 4, 23, 38], ⟨168, true, (28927/200000)⟩⟩, ⟨.polynomial 18, [54, 59, 47, 18, 52, 60, 14], ⟨126, true, (130671/1000000)⟩⟩]
def state17 : List Endpoint := [⟨126, true, (130671/1000000)⟩, ⟨168, true, (28927/200000)⟩, ⟨369, true, (34469/200000)⟩, ⟨56, true, (28423/250000)⟩, ⟨789, true, (186123/1000000)⟩, ⟨16, true, (67759/500000)⟩, ⟨138, true, (39163/250000)⟩, ⟨358, true, (99069/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 42, [43, 13, 66, 54, 25, 53, 30], ⟨67, true, (24917/250000)⟩⟩, ⟨.polynomial 20, [18, 54, 61, 58, 11, 55, 37], ⟨467, true, (65761/500000)⟩⟩, ⟨.polynomial 21, [63, 55, 62, 57, 25, 56, 38], ⟨567, true, (169547/1000000)⟩⟩, ⟨.polynomial 22, [64, 12, 62, 58, 25, 57, 39], ⟨569, true, (214447/1000000)⟩⟩, ⟨.polynomial 23, [75, 47, 33, 3, 18, 56, 44], ⟨678, true, (105359/1000000)⟩⟩, ⟨.polynomial 47, [23, 4, 57], ⟨37, true, (150989/500000)⟩⟩, ⟨.polynomial 43, [5, 72, 49], ⟨69, true, (71417/250000)⟩⟩, ⟨.polynomial 44, [74, 0, 44], ⟨689, false, (494699/1000000)⟩⟩]
def state18 : List Endpoint := [⟨689, false, (494699/1000000)⟩, ⟨69, true, (71417/250000)⟩, ⟨37, true, (150989/500000)⟩, ⟨678, true, (105359/1000000)⟩, ⟨569, true, (214447/1000000)⟩, ⟨567, true, (169547/1000000)⟩, ⟨467, true, (65761/500000)⟩, ⟨67, true, (24917/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [69, 68, 5], ⟨257, true, (355547/1000000)⟩⟩, ⟨.polynomial 29, [70, 68, 5], ⟨259, true, (400447/1000000)⟩⟩, ⟨.polynomial 31, [58, 7, 56], ⟨156, true, (355547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 19, 14, 29, 23, 67, 61], ⟨468, true, (39123/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [40, 64, 11, 30, 26, 41, 16], ⟨689, true, (113573/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [53, 33, 79, 7, 84, 50], ⟨78, false, (580411/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [52, 57, 80, 13, 84, 16], ⟨379, true, (86491/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 10, 82, 14, 89, 26, 80], ⟨236, true, (8029/62500)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (8029/62500)⟩, ⟨379, true, (86491/500000)⟩, ⟨78, false, (580411/1000000)⟩, ⟨689, true, (113573/500000)⟩, ⟨468, true, (39123/250000)⟩, ⟨156, true, (355547/1000000)⟩, ⟨259, true, (400447/1000000)⟩, ⟨257, true, (355547/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [53, 3, 9, 83, 87, 86], ⟨36, true, (54679/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [51, 6, 17, 78, 81, 80], ⟨246, true, (21117/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [52, 7, 18, 79, 83, 25, 24], ⟨368, true, (101123/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [53, 8, 19, 80, 54, 70], ⟨146, false, (123897/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 66, 18, 69, 78, 52, 51], ⟨357, false, (67329/100000)⟩⟩, ⟨.polynomial 32, [16, 64], ⟨89, true, (705209/1000000)⟩⟩, ⟨.polynomial 33, [5, 27, 76], ⟨13, true, (84469/250000)⟩⟩, ⟨.polynomial 34, [92, 90, 11], ⟨48, true, (85623/250000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (85623/250000)⟩, ⟨13, true, (84469/250000)⟩, ⟨89, true, (705209/1000000)⟩, ⟨357, false, (67329/100000)⟩, ⟨146, false, (123897/200000)⟩, ⟨368, true, (101123/1000000)⟩, ⟨246, true, (21117/200000)⟩, ⟨36, true, (54679/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨48, true, (85623/250000)⟩, ⟨13, true, (84469/250000)⟩, ⟨89, true, (705209/1000000)⟩, ⟨357, false, (67329/100000)⟩, ⟨368, true, (101123/1000000)⟩, ⟨246, true, (21117/200000)⟩, ⟨36, true, (54679/500000)⟩, ⟨236, true, (8029/62500)⟩, ⟨379, true, (86491/500000)⟩, ⟨689, true, (113573/500000)⟩, ⟨259, true, (400447/1000000)⟩, ⟨257, true, (355547/1000000)⟩, ⟨689, false, (494699/1000000)⟩, ⟨69, true, (71417/250000)⟩, ⟨467, true, (65761/500000)⟩, ⟨168, true, (28927/200000)⟩, ⟨138, true, (39163/250000)⟩, ⟨37, false, (17507/31250)⟩, ⟨389, true, (2887/25000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨134, false, (219004965221/250000000000)⟩, ⟨125, false, (8263691943/10000000000)⟩, ⟨124, false, (876265387663/1000000000000)⟩, ⟨123, false, (25739663271/40000000000)⟩, ⟨89, false, (873367/1000000)⟩, ⟨69, false, (14555303593/31250000000)⟩, ⟨18, false, (187423/250000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨13, false, (1282535589/1953125000)⟩, ⟨35, false, (13686/15625)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30995034779/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181199/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7415384811/15625000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (678904009/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨35, true, (181199/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 22, 25, 30, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [7, 49, 41], ⟨237, true, (9827/31250)⟩⟩, ⟨.polynomial 37, [6, 50, 15], ⟨247, true, (330107/1000000)⟩⟩, ⟨.polynomial 39, [44, 10, 35], ⟨139, true, (179491/500000)⟩⟩, ⟨.polynomial 7, [64, 46, 9, 47, 33], ⟨356, true, (44671/200000)⟩⟩, ⟨.polynomial 45, [51, 20, 49, 48, 26], ⟨358, true, (1549/15625)⟩⟩, ⟨.polynomial 9, [49, 9, 0, 48, 25], ⟨138, true, (156791/1000000)⟩⟩, ⟨.polynomial 46, [62, 40, 19, 21, 18], ⟨16, true, (13597/100000)⟩⟩, ⟨.polynomial 15, [62, 16, 9, 39, 34], ⟨789, true, (93081/500000)⟩⟩]
def state21 : List Endpoint := [⟨789, true, (93081/500000)⟩, ⟨16, true, (13597/100000)⟩, ⟨138, true, (156791/1000000)⟩, ⟨358, true, (1549/15625)⟩, ⟨356, true, (44671/200000)⟩, ⟨139, true, (179491/500000)⟩, ⟨247, true, (330107/1000000)⟩, ⟨237, true, (9827/31250)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [61, 1, 48, 70, 59, 66, 32], ⟨56, true, (56891/500000)⟩⟩, ⟨.polynomial 17, [52, 11, 43, 69, 6, 65, 37], ⟨369, true, (172357/1000000)⟩⟩, ⟨.polynomial 40, [53, 12, 14, 67, 4, 23, 39], ⟨168, true, (144777/1000000)⟩⟩, ⟨.polynomial 18, [55, 60, 48, 18, 53, 61, 14], ⟨126, true, (8169/62500)⟩⟩, ⟨.polynomial 42, [44, 13, 67, 55, 25, 54, 31], ⟨67, true, (19989/200000)⟩⟩, ⟨.polynomial 20, [18, 55, 62, 59, 11, 56, 38], ⟨467, true, (32889/250000)⟩⟩, ⟨.polynomial 21, [64, 56, 63, 58, 25, 57, 39], ⟨567, true, (21197/125000)⟩⟩, ⟨.polynomial 22, [65, 12, 63, 59, 25, 58, 40], ⟨569, true, (107253/500000)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (107253/500000)⟩, ⟨567, true, (21197/125000)⟩, ⟨467, true, (32889/250000)⟩, ⟨67, true, (19989/200000)⟩, ⟨126, true, (8169/62500)⟩, ⟨168, true, (144777/1000000)⟩, ⟨369, true, (172357/1000000)⟩, ⟨56, true, (56891/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 23, [76, 48, 34, 3, 18, 57, 45], ⟨678, true, (1647/15625)⟩⟩, ⟨.polynomial 47, [23, 4, 58], ⟨37, true, (302303/1000000)⟩⟩, ⟨.polynomial 43, [5, 73, 50], ⟨69, true, (57189/200000)⟩⟩, ⟨.polynomial 44, [75, 0, 45], ⟨689, false, (247211/500000)⟩⟩, ⟨.polynomial 28, [70, 69, 5], ⟨257, true, (44447/125000)⟩⟩, ⟨.polynomial 29, [71, 69, 5], ⟨259, true, (200253/500000)⟩⟩, ⟨.polynomial 31, [59, 7, 57], ⟨156, true, (44447/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 19, 14, 29, 23, 68, 62], ⟨468, true, (7831/50000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (7831/50000)⟩, ⟨156, true, (44447/125000)⟩, ⟨259, true, (200253/500000)⟩, ⟨257, true, (44447/125000)⟩, ⟨689, false, (247211/500000)⟩, ⟨69, true, (57189/200000)⟩, ⟨37, true, (302303/1000000)⟩, ⟨678, true, (1647/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [41, 65, 11, 30, 26, 42, 16], ⟨689, true, (9087/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [54, 33, 80, 7, 85, 51], ⟨78, false, (580401/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [53, 58, 81, 13, 85, 16], ⟨379, true, (34597/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 10, 83, 14, 90, 26, 81], ⟨236, true, (64243/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [54, 3, 9, 84, 88, 87], ⟨36, true, (6837/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,4, false⟩, [52, 6, 17, 79, 82, 81], ⟨246, true, (13199/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [53, 7, 18, 80, 84, 25, 24], ⟨368, true, (101149/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [54, 8, 19, 81, 55, 71], ⟨146, false, (123889/200000)⟩⟩]
def state24 : List Endpoint := [⟨146, false, (123889/200000)⟩, ⟨368, true, (101149/1000000)⟩, ⟨246, true, (13199/125000)⟩, ⟨36, true, (6837/62500)⟩, ⟨236, true, (64243/500000)⟩, ⟨379, true, (34597/200000)⟩, ⟨78, false, (580401/1000000)⟩, ⟨689, true, (9087/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨146, false, (123889/200000)⟩, ⟨368, true, (101149/1000000)⟩, ⟨246, true, (13199/125000)⟩, ⟨36, true, (6837/62500)⟩, ⟨236, true, (64243/500000)⟩, ⟨379, true, (34597/200000)⟩, ⟨689, true, (9087/40000)⟩, ⟨468, true, (7831/50000)⟩, ⟨259, true, (200253/500000)⟩, ⟨257, true, (44447/125000)⟩, ⟨689, false, (247211/500000)⟩, ⟨69, true, (57189/200000)⟩, ⟨678, true, (1647/15625)⟩, ⟨467, true, (32889/250000)⟩, ⟨168, true, (144777/1000000)⟩, ⟨16, true, (13597/100000)⟩, ⟨138, true, (156791/1000000)⟩, ⟨37, false, (17507/31250)⟩, ⟨389, true, (2887/25000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨134, false, (219004965221/250000000000)⟩, ⟨125, false, (8263691943/10000000000)⟩, ⟨124, false, (876265387663/1000000000000)⟩, ⟨123, false, (25739663271/40000000000)⟩, ⟨89, false, (873367/1000000)⟩, ⟨69, false, (14555303593/31250000000)⟩, ⟨18, false, (187423/250000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨13, false, (1282535589/1953125000)⟩, ⟨35, false, (13686/15625)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30995034779/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181199/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7415384811/15625000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (678904009/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨35, true, (181199/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, 18, 21, 25, 26, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 35, 13, 38, 47, 21, 20], ⟨357, false, (673277/1000000)⟩⟩, ⟨.polynomial 32, [13, 33], ⟨89, true, (352629/500000)⟩⟩, ⟨.polynomial 33, [5, 17, 45], ⟨13, true, (169181/500000)⟩⟩, ⟨.polynomial 34, [60, 58, 10], ⟨48, true, (17131/50000)⟩⟩, ⟨.polynomial 36, [8, 53, 45], ⟨237, true, (157243/500000)⟩⟩, ⟨.polynomial 37, [7, 54, 18], ⟨247, true, (82537/250000)⟩⟩, ⟨.polynomial 39, [48, 11, 39], ⟨139, true, (71797/200000)⟩⟩, ⟨.polynomial 7, [67, 50, 10, 51, 37], ⟨356, true, (223393/1000000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (223393/1000000)⟩, ⟨139, true, (71797/200000)⟩, ⟨247, true, (82537/250000)⟩, ⟨237, true, (157243/500000)⟩, ⟨48, true, (17131/50000)⟩, ⟨13, true, (169181/500000)⟩, ⟨89, true, (352629/500000)⟩, ⟨357, false, (673277/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 45, [55, 24, 53, 52, 30], ⟨358, true, (24789/250000)⟩⟩, ⟨.polynomial 9, [53, 10, 0, 52, 29], ⟨138, true, (15683/100000)⟩⟩, ⟨.polynomial 46, [65, 44, 21, 24, 20], ⟨16, true, (13621/100000)⟩⟩, ⟨.polynomial 15, [65, 17, 9, 43, 38], ⟨789, true, (93089/500000)⟩⟩, ⟨.polynomial 16, [64, 1, 52, 73, 63, 69, 36], ⟨56, true, (11383/100000)⟩⟩, ⟨.polynomial 17, [56, 11, 47, 72, 6, 68, 41], ⟨369, true, (43091/250000)⟩⟩, ⟨.polynomial 40, [57, 12, 15, 70, 4, 25, 43], ⟨168, true, (144851/1000000)⟩⟩, ⟨.polynomial 18, [59, 64, 52, 19, 57, 65, 14], ⟨126, true, (13071/100000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (13071/100000)⟩, ⟨168, true, (144851/1000000)⟩, ⟨369, true, (43091/250000)⟩, ⟨56, true, (11383/100000)⟩, ⟨789, true, (93089/500000)⟩, ⟨16, true, (13621/100000)⟩, ⟨138, true, (15683/100000)⟩, ⟨358, true, (24789/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 42, [48, 13, 70, 59, 27, 58, 35], ⟨67, true, (100051/1000000)⟩⟩, ⟨.polynomial 20, [19, 59, 66, 63, 11, 60, 42], ⟨467, true, (131563/1000000)⟩⟩, ⟨.polynomial 21, [68, 60, 67, 62, 27, 61, 43], ⟨567, true, (8479/50000)⟩⟩, ⟨.polynomial 22, [69, 12, 67, 63, 27, 62, 44], ⟨569, true, (42903/200000)⟩⟩, ⟨.polynomial 23, [79, 52, 38, 3, 18, 61, 49], ⟨678, true, (26357/250000)⟩⟩, ⟨.polynomial 47, [24, 4, 62], ⟨37, true, (302443/1000000)⟩⟩, ⟨.polynomial 43, [5, 76, 54], ⟨69, true, (286051/1000000)⟩⟩, ⟨.polynomial 44, [78, 0, 49], ⟨689, false, (123579/250000)⟩⟩]
def state27 : List Endpoint := [⟨689, false, (123579/250000)⟩, ⟨69, true, (286051/1000000)⟩, ⟨37, true, (302443/1000000)⟩, ⟨678, true, (26357/250000)⟩, ⟨569, true, (42903/200000)⟩, ⟨567, true, (8479/50000)⟩, ⟨467, true, (131563/1000000)⟩, ⟨67, true, (100051/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 28, [74, 73, 5], ⟨257, true, (17779/50000)⟩⟩, ⟨.polynomial 29, [75, 73, 5], ⟨259, true, (80103/200000)⟩⟩, ⟨.polynomial 31, [63, 7, 61], ⟨156, true, (17779/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 19, 14, 30, 23, 72, 66], ⟨468, true, (156663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [45, 69, 11, 31, 26, 46, 16], ⟨689, true, (22719/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [58, 34, 83, 7, 88, 55], ⟨78, false, (580397/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [57, 62, 84, 13, 88, 16], ⟨379, true, (86493/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 10, 86, 14, 93, 26, 84], ⟨236, true, (128489/1000000)⟩⟩]
def state28 : List Endpoint := [⟨236, true, (128489/1000000)⟩, ⟨379, true, (86493/500000)⟩, ⟨78, false, (580397/1000000)⟩, ⟨689, true, (22719/100000)⟩, ⟨468, true, (156663/1000000)⟩, ⟨156, true, (17779/50000)⟩, ⟨259, true, (80103/200000)⟩, ⟨257, true, (17779/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨236, true, (128489/1000000)⟩, ⟨379, true, (86493/500000)⟩, ⟨689, true, (22719/100000)⟩, ⟨468, true, (156663/1000000)⟩, ⟨156, true, (17779/50000)⟩, ⟨259, true, (80103/200000)⟩, ⟨257, true, (17779/50000)⟩, ⟨689, false, (123579/250000)⟩, ⟨69, true, (286051/1000000)⟩, ⟨678, true, (26357/250000)⟩, ⟨467, true, (131563/1000000)⟩, ⟨126, true, (13071/100000)⟩, ⟨168, true, (144851/1000000)⟩, ⟨16, true, (13621/100000)⟩, ⟨138, true, (15683/100000)⟩, ⟨358, true, (24789/250000)⟩, ⟨37, false, (17507/31250)⟩, ⟨389, true, (2887/25000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨134, false, (219004965221/250000000000)⟩, ⟨125, false, (8263691943/10000000000)⟩, ⟨124, false, (876265387663/1000000000000)⟩, ⟨123, false, (25739663271/40000000000)⟩, ⟨89, false, (873367/1000000)⟩, ⟨69, false, (14555303593/31250000000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨13, false, (1282535589/1953125000)⟩, ⟨35, false, (13686/15625)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30995034779/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181199/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1939/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (678904009/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨35, true, (181199/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 14, 16, 17, 21, 22, 23, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [25, 2, 8, 52, 56, 55], ⟨36, true, (54703/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [23, 5, 12, 48, 51, 16, 15], ⟨368, true, (101157/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [24, 6, 13, 49, 25, 40], ⟨146, false, (309719/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [0, 36, 13, 39, 47, 23, 22], ⟨357, false, (336637/500000)⟩⟩, ⟨.polynomial 32, [13, 34], ⟨89, true, (352639/500000)⟩⟩, ⟨.polynomial 33, [4, 18, 46], ⟨13, true, (42327/125000)⟩⟩, ⟨.polynomial 34, [60, 58, 9], ⟨48, true, (342663/1000000)⟩⟩, ⟨.polynomial 36, [7, 53, 46], ⟨237, true, (314489/1000000)⟩⟩]
def state29 : List Endpoint := [⟨237, true, (314489/1000000)⟩, ⟨48, true, (342663/1000000)⟩, ⟨13, true, (42327/125000)⟩, ⟨89, true, (352639/500000)⟩, ⟨357, false, (336637/500000)⟩, ⟨146, false, (309719/500000)⟩, ⟨368, true, (101157/1000000)⟩, ⟨36, true, (54703/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 39, [48, 9, 39], ⟨139, true, (179493/500000)⟩⟩, ⟨.polynomial 7, [66, 50, 8, 51, 37], ⟨356, true, (13963/62500)⟩⟩, ⟨.polynomial 45, [54, 24, 53, 52, 31], ⟨358, true, (49581/500000)⟩⟩, ⟨.polynomial 9, [53, 9, 0, 52, 30], ⟨138, true, (78421/500000)⟩⟩, ⟨.polynomial 46, [64, 44, 20, 24, 19], ⟨16, true, (136313/1000000)⟩⟩, ⟨.polynomial 15, [64, 15, 8, 43, 39], ⟨789, true, (37237/200000)⟩⟩, ⟨.polynomial 16, [63, 1, 52, 72, 62, 68, 37], ⟨56, true, (2277/20000)⟩⟩, ⟨.polynomial 40, [56, 10, 13, 68, 3, 23, 42], ⟨168, true, (72439/500000)⟩⟩]
def state30 : List Endpoint := [⟨168, true, (72439/500000)⟩, ⟨56, true, (2277/20000)⟩, ⟨789, true, (37237/200000)⟩, ⟨16, true, (136313/1000000)⟩, ⟨138, true, (78421/500000)⟩, ⟨358, true, (49581/500000)⟩, ⟨356, true, (13963/62500)⟩, ⟨139, true, (179493/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 18, [58, 62, 51, 16, 56, 63, 12], ⟨126, true, (130711/1000000)⟩⟩, ⟨.polynomial 42, [47, 11, 68, 58, 25, 57, 35], ⟨67, true, (100101/1000000)⟩⟩, ⟨.polynomial 21, [65, 58, 64, 60, 24, 59, 42], ⟨567, true, (169581/1000000)⟩⟩, ⟨.polynomial 22, [66, 10, 64, 61, 24, 60, 43], ⟨569, true, (53629/250000)⟩⟩, ⟨.polynomial 23, [76, 50, 37, 2, 15, 59, 47], ⟨678, true, (105437/1000000)⟩⟩, ⟨.polynomial 47, [20, 3, 60], ⟨37, true, (302507/1000000)⟩⟩, ⟨.polynomial 43, [4, 73, 52], ⟨69, true, (286101/1000000)⟩⟩, ⟨.polynomial 44, [75, 0, 48], ⟨689, false, (247133/500000)⟩⟩]
def state31 : List Endpoint := [⟨689, false, (247133/500000)⟩, ⟨69, true, (286101/1000000)⟩, ⟨37, true, (302507/1000000)⟩, ⟨678, true, (105437/1000000)⟩, ⟨569, true, (53629/250000)⟩, ⟨567, true, (169581/1000000)⟩, ⟨67, true, (100101/1000000)⟩, ⟨126, true, (130711/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 29, [71, 69, 4], ⟨259, true, (100129/250000)⟩⟩, ⟨.polynomial 31, [60, 6, 58], ⟨156, true, (355581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 16, 11, 25, 19, 69, 63], ⟨468, true, (156679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [43, 66, 9, 26, 22, 44, 13], ⟨689, true, (227197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [55, 29, 79, 6, 84, 53], ⟨78, false, (145099/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 8, 81, 11, 88, 21, 79], ⟨236, true, (12849/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [55, 2, 7, 82, 86, 85], ⟨36, true, (27353/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [53, 5, 14, 78, 81, 20, 19], ⟨368, true, (101159/1000000)⟩⟩]
def state32 : List Endpoint := [⟨368, true, (101159/1000000)⟩, ⟨36, true, (27353/250000)⟩, ⟨236, true, (12849/100000)⟩, ⟨78, false, (145099/250000)⟩, ⟨689, true, (227197/1000000)⟩, ⟨468, true, (156679/1000000)⟩, ⟨156, true, (355581/1000000)⟩, ⟨259, true, (100129/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨368, true, (101159/1000000)⟩, ⟨36, true, (27353/250000)⟩, ⟨236, true, (12849/100000)⟩, ⟨689, true, (227197/1000000)⟩, ⟨468, true, (156679/1000000)⟩, ⟨259, true, (100129/250000)⟩, ⟨689, false, (247133/500000)⟩, ⟨69, true, (286101/1000000)⟩, ⟨678, true, (105437/1000000)⟩, ⟨126, true, (130711/1000000)⟩, ⟨168, true, (72439/500000)⟩, ⟨16, true, (136313/1000000)⟩, ⟨138, true, (78421/500000)⟩, ⟨37, false, (17507/31250)⟩, ⟨389, true, (2887/25000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨134, false, (219004965221/250000000000)⟩, ⟨124, false, (876265387663/1000000000000)⟩, ⟨89, false, (873367/1000000)⟩, ⟨69, false, (14555303593/31250000000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨13, false, (1282535589/1953125000)⟩, ⟨35, false, (13686/15625)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30995034779/250000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181199/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1939/15625)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (678904009/3906250000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨35, true, (181199/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 4, 5, 7, 8, 9, 11, 15, 16, 19, 20, 48, 49, 50, 51, 53, 55, 57, 58, 59, 60, 61, 62, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [8, 24], ⟨89, true, (705287/1000000)⟩⟩, ⟨.polynomial 33, [2, 12, 33], ⟨13, true, (13549/40000)⟩⟩, ⟨.polynomial 34, [45, 43, 6], ⟨48, true, (342679/1000000)⟩⟩, ⟨.polynomial 48, [5, 12, 35], ⟨123, true, (352201/1000000)⟩⟩, ⟨.polynomial 7, [50, 36, 5, 37, 26], ⟨356, true, (44683/200000)⟩⟩, ⟨.polynomial 45, [40, 17, 39, 38, 22], ⟨358, true, (99163/1000000)⟩⟩, ⟨.polynomial 9, [39, 6, 0, 38, 22], ⟨138, true, (31369/200000)⟩⟩, ⟨.polynomial 46, [48, 32, 14, 17, 13], ⟨16, true, (136357/1000000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (136357/1000000)⟩, ⟨138, true, (31369/200000)⟩, ⟨358, true, (99163/1000000)⟩, ⟨356, true, (44683/200000)⟩, ⟨123, true, (352201/1000000)⟩, ⟨48, true, (342679/1000000)⟩, ⟨13, true, (13549/40000)⟩, ⟨89, true, (705287/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 15, [48, 11, 7, 32, 28], ⟨789, true, (46547/250000)⟩⟩, ⟨.polynomial 16, [47, 1, 38, 56, 46, 52, 27], ⟨56, true, (113859/1000000)⟩⟩, ⟨.polynomial 40, [42, 9, 10, 52, 3, 17, 31], ⟨168, true, (14489/100000)⟩⟩, ⟨.polynomial 42, [35, 9, 51, 43, 18, 42, 26], ⟨67, true, (100123/1000000)⟩⟩, ⟨.polynomial 23, [57, 36, 26, 0, 11, 42, 33], ⟨678, true, (105441/1000000)⟩⟩, ⟨.polynomial 43, [1, 53, 37], ⟨69, true, (286123/1000000)⟩⟩, ⟨.polynomial 44, [55, 0, 33], ⟨689, false, (123561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [38, 10, 5, 16, 12, 49, 43], ⟨468, true, (31337/200000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (31337/200000)⟩, ⟨689, false, (123561/250000)⟩, ⟨69, true, (286123/1000000)⟩, ⟨678, true, (105441/1000000)⟩, ⟨67, true, (100123/1000000)⟩, ⟨168, true, (14489/100000)⟩, ⟨56, true, (113859/1000000)⟩, ⟨789, true, (46547/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [29, 46, 4, 17, 15, 30, 7], ⟨689, true, (142/625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [36, 0, 3, 58, 62, 61], ⟨36, true, (21883/200000)⟩⟩, ⟨.polynomial 32, [5, 42], ⟨89, true, (705291/1000000)⟩⟩, ⟨.polynomial 33, [1, 11, 51], ⟨13, true, (84693/250000)⟩⟩, ⟨.polynomial 34, [63, 61, 4], ⟨48, true, (68537/200000)⟩⟩, ⟨.polynomial 7, [67, 53, 3, 54, 43], ⟨356, true, (111709/500000)⟩⟩, ⟨.polynomial 46, [63, 47, 8, 11, 7], ⟨16, true, (17047/125000)⟩⟩, ⟨.polynomial 16, [61, 0, 52, 70, 60, 66, 41], ⟨56, true, (113863/1000000)⟩⟩]
def state35 : List Endpoint := [⟨56, true, (113863/1000000)⟩, ⟨16, true, (17047/125000)⟩, ⟨356, true, (111709/500000)⟩, ⟨48, true, (68537/200000)⟩, ⟨13, true, (84693/250000)⟩, ⟨89, true, (705291/1000000)⟩, ⟨36, true, (21883/200000)⟩, ⟨689, true, (142/625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨56, true, (113863/1000000)⟩, ⟨356, true, (111709/500000)⟩, ⟨48, true, (68537/200000)⟩, ⟨13, true, (84693/250000)⟩, ⟨89, true, (705291/1000000)⟩, ⟨36, true, (21883/200000)⟩, ⟨69, true, (286123/1000000)⟩, ⟨123, true, (352201/1000000)⟩, ⟨259, true, (100129/250000)⟩, ⟨389, true, (2887/25000)⟩, ⟨139, false, (83344058841/125000000000)⟩, ⟨356, false, (526261/1000000)⟩, ⟨39, false, (103416834081/125000000000)⟩, ⟨35, false, (13686/15625)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (54203083407/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 2, 3, 4, 5, 6, 10, 20, 29, 38, 39, 40, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 58, 60, 61, 63, 64, 65, 67, 68, 69, 72] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 42, [14, 3, 26, 21, 6, 20, 10], ⟨67, true, (100133/1000000)⟩⟩, ⟨.polynomial 23, [31, 15, 10, 0, 5, 20, 13], ⟨678, true, (105443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [15, 3, 2, 7, 4, 24, 20], ⟨468, true, (156687/1000000)⟩⟩, ⟨.polynomial 32, [1, 17], ⟨89, true, (705293/1000000)⟩⟩, ⟨.polynomial 34, [32, 31, 1], ⟨48, true, (342687/1000000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (342687/1000000)⟩, ⟨89, true, (705293/1000000)⟩, ⟨468, true, (156687/1000000)⟩, ⟨678, true, (105443/1000000)⟩, ⟨67, true, (100133/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-342687/1000000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-705293/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-352201/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-100129/250000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation24
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation24
def factor24 : Polynomial := [((526261/1000000),[4, 13]), ((768783/1000000),[2, 13]), ((-526261/1000000),[12]), ((-768783/1000000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (342687/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((342687/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (705293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((705293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (352201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((352201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (100129/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((100129/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (526261/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((526261/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((128031/1000000),(89227/200000)), ((37327/250000),(236893/500000)), ((725979/1000000),(875617/1000000)), ((29391/62500),(875617/1000000)), ((362547/500000),(875617/1000000)), ((54789/100000),(109529/125000)), ((14069/40000),(272059/500000)), ((220593/1000000),(203183/500000)), ((30979/200000),(201603/500000)), ((116901/250000),(391583/500000)), ((436051/500000),1), ((128031/1000000),(53303/100000)), ((62149/500000),(475201/1000000)), ((212707/250000),1)]

def box0 : Box := [((2533/20000),(228861/500000)), ((141597/1000000),(236999/500000)), ((181199/250000),(13686/15625)), ((11733/25000),(13686/15625)), ((181199/250000),(13686/15625)), ((545313/1000000),(35053/40000)), ((349643/1000000),(136607/250000)), ((43807/200000),(81887/200000)), ((30891/200000),(205319/500000)), ((233023/500000),(783303/1000000)), ((435249/500000),1), ((2533/20000),(533217/1000000)), ((2481/20000),(118847/250000)), ((423891/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(2533/20000)⟩, ⟨1,13,true,(423891/500000)⟩, ⟨2,3,true,(11733/25000)⟩, ⟨2,11,false,(533217/1000000)⟩, ⟨3,0,false,(228861/500000)⟩, ⟨4,11,true,(2533/20000)⟩, ⟨5,1,false,(236999/500000)⟩, ⟨6,12,false,(118847/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((2533/20000),(228861/500000)), ((141597/1000000),(236999/500000)), ((181199/250000),(875877/1000000)), ((11733/25000),(13686/15625)), ((90631/125000),(13686/15625)), ((136849/250000),(438153/500000)), ((349643/1000000),(136607/250000)), ((4393/20000),(81887/200000)), ((30891/200000),(101219/250000)), ((233023/500000),(195811/250000)), ((217691/250000),1), ((2533/20000),(533217/1000000)), ((2481/20000),(118847/250000)), ((423891/500000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(90631/125000)⟩, ⟨7,5,true,(136849/250000)⟩, ⟨8,2,false,(875877/1000000)⟩, ⟨8,10,true,(217691/250000)⟩, ⟨9,5,false,(438153/500000)⟩, ⟨10,8,false,(101219/250000)⟩, ⟨11,9,false,(195811/250000)⟩, ⟨12,7,true,(4393/20000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12677/100000),(228861/500000)), ((28453/200000),(236999/500000)), ((90631/125000),(875857/1000000)), ((11733/25000),(13686/15625)), ((90631/125000),(875877/1000000)), ((136849/250000),(438153/500000)), ((349643/1000000),(545553/1000000)), ((4393/20000),(81887/200000)), ((77347/500000),(101219/250000)), ((233023/500000),(195811/250000)), ((217691/250000),1), ((12677/100000),(533217/1000000)), ((2481/20000),(118847/250000)), ((423891/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(77347/500000)⟩, ⟨14,1,true,(28453/200000)⟩, ⟨14,6,false,(545553/1000000)⟩, ⟨15,2,true,(90631/125000)⟩, ⟨15,4,false,(875877/1000000)⟩, ⟨16,0,true,(12677/100000)⟩, ⟨17,11,true,(12677/100000)⟩, ⟨18,2,false,(875857/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12677/100000),(454111/1000000)), ((28453/200000),(236999/500000)), ((90717/125000),(875857/1000000)), ((11733/25000),(875857/1000000)), ((90631/125000),(875857/1000000)), ((136849/250000),(438153/500000)), ((350089/1000000),(545553/1000000)), ((4393/20000),(203183/500000)), ((77347/500000),(101219/250000)), ((466661/1000000),(195811/250000)), ((217691/250000),1), ((12677/100000),(533217/1000000)), ((31019/250000),(118847/250000)), ((423891/500000),1)]
def cutGroup3 : List Cut := [⟨19,4,false,(875857/1000000)⟩, ⟨20,12,true,(31019/250000)⟩, ⟨21,9,true,(466661/1000000)⟩, ⟨22,3,false,(875857/1000000)⟩, ⟨23,6,true,(350089/1000000)⟩, ⟨24,7,false,(203183/500000)⟩, ⟨1,0,false,(454111/1000000)⟩, ⟨1,2,true,(90717/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12677/100000),(446887/1000000)), ((28453/200000),(236971/500000)), ((90717/125000),(875857/1000000)), ((469457/1000000),(875857/1000000)), ((362531/500000),(875857/1000000)), ((547523/1000000),(438153/500000)), ((350089/1000000),(545553/1000000)), ((4393/20000),(203183/500000)), ((77347/500000),(101219/250000)), ((466661/1000000),(195811/250000)), ((217691/250000),1), ((12677/100000),(53317/100000)), ((31019/250000),(475341/1000000)), ((850329/1000000),1)]
def cutGroup4 : List Cut := [⟨1,13,true,(850329/1000000)⟩, ⟨2,3,true,(469457/1000000)⟩, ⟨2,11,false,(53317/100000)⟩, ⟨3,0,false,(446887/1000000)⟩, ⟨5,1,false,(236971/500000)⟩, ⟨6,12,false,(475341/1000000)⟩, ⟨7,4,true,(362531/500000)⟩, ⟨7,5,true,(547523/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12677/100000),(446887/1000000)), ((73421/500000),(236971/500000)), ((90717/125000),(875857/1000000)), ((469457/1000000),(875857/1000000)), ((362531/500000),(875857/1000000)), ((547523/1000000),(438147/500000)), ((350089/1000000),(544267/1000000)), ((21977/100000),(203183/500000)), ((30959/200000),(404151/1000000)), ((466661/1000000),(783227/1000000)), ((435807/500000),1), ((12677/100000),(53317/100000)), ((31019/250000),(475341/1000000)), ((850329/1000000),1)]
def cutGroup5 : List Cut := [⟨8,10,true,(435807/500000)⟩, ⟨9,5,false,(438147/500000)⟩, ⟨10,8,false,(404151/1000000)⟩, ⟨11,9,false,(783227/1000000)⟩, ⟨12,7,true,(21977/100000)⟩, ⟨13,8,true,(30959/200000)⟩, ⟨14,1,true,(73421/500000)⟩, ⟨14,6,false,(544267/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((127569/1000000),(446887/1000000)), ((73421/500000),(236971/500000)), ((90717/125000),(875717/1000000)), ((469457/1000000),(875717/1000000)), ((362531/500000),(875717/1000000)), ((547523/1000000),(876271/1000000)), ((350089/1000000),(544267/1000000)), ((21977/100000),(203183/500000)), ((30959/200000),(404151/1000000)), ((466781/1000000),(783227/1000000)), ((435807/500000),1), ((127569/1000000),(53317/100000)), ((62107/500000),(475341/1000000)), ((850329/1000000),1)]
def cutGroup6 : List Cut := [⟨16,0,true,(127569/1000000)⟩, ⟨17,11,true,(127569/1000000)⟩, ⟨18,2,false,(875717/1000000)⟩, ⟨19,4,false,(875717/1000000)⟩, ⟨25,5,false,(876271/1000000)⟩, ⟨20,12,true,(62107/500000)⟩, ⟨21,9,true,(466781/1000000)⟩, ⟨22,3,false,(875717/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127593/1000000),(89227/200000)), ((73421/500000),(236971/500000)), ((725979/1000000),(875717/1000000)), ((29391/62500),(875717/1000000)), ((362531/500000),(875717/1000000)), ((547523/1000000),(876271/1000000)), ((43937/125000),(544267/1000000)), ((21977/100000),(203183/500000)), ((30959/200000),(404151/1000000)), ((466781/1000000),(783227/1000000)), ((435807/500000),1), ((127593/1000000),(53303/100000)), ((62107/500000),(475341/1000000)), ((212707/250000),1)]
def cutGroup7 : List Cut := [⟨23,6,true,(43937/125000)⟩, ⟨0,0,true,(127593/1000000)⟩, ⟨1,2,true,(725979/1000000)⟩, ⟨1,13,true,(212707/250000)⟩, ⟨2,3,true,(29391/62500)⟩, ⟨2,11,false,(53303/100000)⟩, ⟨3,0,false,(89227/200000)⟩, ⟨4,11,true,(127593/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127593/1000000),(89227/200000)), ((73421/500000),(236893/500000)), ((725979/1000000),(87569/100000)), ((29391/62500),(875717/1000000)), ((362547/500000),(875717/1000000)), ((54789/100000),(109531/125000)), ((43937/125000),(544267/1000000)), ((21977/100000),(203183/500000)), ((30959/200000),(201603/500000)), ((466781/1000000),(783227/1000000)), ((436051/500000),1), ((127593/1000000),(53303/100000)), ((62107/500000),(475201/1000000)), ((212707/250000),1)]
def cutGroup8 : List Cut := [⟨5,1,false,(236893/500000)⟩, ⟨6,12,false,(475201/1000000)⟩, ⟨7,4,true,(362547/500000)⟩, ⟨7,5,true,(54789/100000)⟩, ⟨8,2,false,(87569/100000)⟩, ⟨8,10,true,(436051/500000)⟩, ⟨9,5,false,(109531/125000)⟩, ⟨10,8,false,(201603/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128031/1000000),(89227/200000)), ((37327/250000),(236893/500000)), ((725979/1000000),(87569/100000)), ((29391/62500),(875717/1000000)), ((362547/500000),(87569/100000)), ((54789/100000),(109531/125000)), ((43937/125000),(272059/500000)), ((220593/1000000),(203183/500000)), ((30979/200000),(201603/500000)), ((466781/1000000),(391583/500000)), ((436051/500000),1), ((128031/1000000),(53303/100000)), ((62107/500000),(475201/1000000)), ((212707/250000),1)]
def cutGroup9 : List Cut := [⟨11,9,false,(391583/500000)⟩, ⟨12,7,true,(220593/1000000)⟩, ⟨13,8,true,(30979/200000)⟩, ⟨14,1,true,(37327/250000)⟩, ⟨14,6,false,(272059/500000)⟩, ⟨15,4,false,(87569/100000)⟩, ⟨16,0,true,(128031/1000000)⟩, ⟨17,11,true,(128031/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,2,false,(875617/1000000)⟩, ⟨19,4,false,(875617/1000000)⟩, ⟨25,5,false,(109529/125000)⟩, ⟨20,12,true,(62149/500000)⟩, ⟨21,9,true,(116901/250000)⟩, ⟨22,3,false,(875617/1000000)⟩, ⟨23,6,true,(14069/40000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  exact coordinate_bounds p hbox hs hstate36


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmmpp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmppmmppp
