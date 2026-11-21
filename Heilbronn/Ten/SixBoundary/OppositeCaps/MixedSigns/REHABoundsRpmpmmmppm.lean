module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmpmmmpp

/-! The scalar contradiction of the HA/RE route BoundsRpmpmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmmppm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((2915668689/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-251451279/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-4567872229/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-42409039563/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-88270807251/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-39545809371/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((10838557667/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-759/5000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-124156097/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-25627037399/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3458047599/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨349, false, (408528037317/500000000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (237773221929/500000000000)⟩, ⟨127, false, (645300821119/1000000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨248, false, (32914841319/50000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨239, false, (752443/1000000)⟩, ⟨123, false, (658302598941/1000000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨79, false, (673449372281/1000000000000)⟩, ⟨17, false, (58842610509/100000000000)⟩, ⟨59, false, (130285193577/200000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨29, false, (236304702297/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (25407193809/125000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨349, true, (75789481917/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (35512892071/100000000000)⟩, ⟨249, true, (337904770857/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (16433482303/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((16433482303/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (75129/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((75129/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (148659/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((148659/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (876221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((876221/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (408528037317/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((408528037317/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (874887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((874887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (237773221929/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((237773221929/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (645300821119/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((645300821119/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (206327629623/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((206327629623/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (32914841319/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((32914841319/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (874887/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((874887/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (752443/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((752443/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (658302598941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((658302598941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (752443/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((752443/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (658302598941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((658302598941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,9) true (673449372281/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((673449372281/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (58842610509/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((58842610509/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (130285193577/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((130285193577/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (65829607509/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((65829607509/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (413404572073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((413404572073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (65829607509/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((65829607509/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (876221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((876221/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51495480051/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51495480051/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (236304702297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((236304702297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (25407193809/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-25407193809/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (125113/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-125113/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133177/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133177/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (75789481917/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-75789481917/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (267161981249/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-267161981249/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (123779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-123779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (35512892071/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-35512892071/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (337904770857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-337904770857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (54891678409/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-54891678409/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (43672370377/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-43672370377/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11004519949/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11004519949/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (133177/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-133177/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5433953627/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5433953627/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 3 5 1 7 8
def clause : Clause := [[(-1,[157, 38]), (-1,[178, 35]), (-1,[578, 13]), (1,[158, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,2,3,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (477481/250000)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (11/20) (38/125) (477481/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (11/20) (75789481917/250000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (75789481917/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmpp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-75789481917/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 63, 70, 69, 19], ⟨25, true, (10557/50000)⟩⟩, ⟨.polynomial 1, [57, 42, 55, 44, 15], ⟨138, true, (1149/10000)⟩⟩, ⟨.polynomial 2, [54, 38, 50, 45, 14], ⟨146, true, (19129/125000)⟩⟩, ⟨.polynomial 3, [52, 39, 51, 42, 15], ⟨156, true, (62713/500000)⟩⟩, ⟨.polynomial 4, [60, 31, 50, 43, 12], ⟨139, true, (211523/1000000)⟩⟩, ⟨.polynomial 5, [57, 32, 51, 38, 13], ⟨149, true, (104149/1000000)⟩⟩, ⟨.polynomial 6, [34, 73, 30, 75, 32, 74, 6], ⟨37, true, (114877/1000000)⟩⟩, ⟨.polynomial 7, [63, 71, 43, 6, 55, 76, 25], ⟨236, true, (144501/1000000)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (144501/1000000)⟩, ⟨37, true, (114877/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨139, true, (211523/1000000)⟩, ⟨156, true, (62713/500000)⟩, ⟨146, true, (19129/125000)⟩, ⟨138, true, (1149/10000)⟩, ⟨25, true, (10557/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 71, 33, 77, 3, 72, 26], ⟨369, true, (28911/200000)⟩⟩, ⟨.polynomial 9, [66, 71, 48, 81, 65, 73, 17], ⟨36, true, (61453/500000)⟩⟩, ⟨.polynomial 10, [63, 72, 43, 82, 62, 74, 18], ⟨46, true, (95637/1000000)⟩⟩, ⟨.polynomial 11, [80, 62, 49, 85, 4, 64, 25], ⟨57, true, (65153/500000)⟩⟩, ⟨.polynomial 12, [50, 62, 46, 65, 49, 63, 26], ⟨579, true, (11183/100000)⟩⟩, ⟨.polynomial 13, [37, 71, 48, 65, 11, 64, 22], ⟨137, true, (26639/200000)⟩⟩, ⟨.polynomial 14, [88, 52, 65, 83, 85, 58, 27], ⟨47, true, (12829/125000)⟩⟩, ⟨.polynomial 15, [0, 52, 74, 59, 80, 53, 36], ⟨479, true, (12713/125000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (12713/125000)⟩, ⟨47, true, (12829/125000)⟩, ⟨137, true, (26639/200000)⟩, ⟨579, true, (11183/100000)⟩, ⟨57, true, (65153/500000)⟩, ⟨46, true, (95637/1000000)⟩, ⟨36, true, (61453/500000)⟩, ⟨369, true, (28911/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 54, 63, 60, 67, 55, 29], ⟨147, true, (89791/500000)⟩⟩, ⟨.polynomial 17, [16, 53, 81, 73, 89, 56, 37], ⟨256, true, (144501/1000000)⟩⟩, ⟨.polynomial 18, [82, 13, 78, 57, 81, 54, 38], ⟨569, true, (28911/200000)⟩⟩, ⟨.polynomial 19, [72, 5, 51, 75, 70, 58, 24], ⟨257, true, (112879/1000000)⟩⟩, ⟨.polynomial 20, [95, 52, 89, 71, 19, 62, 33], ⟨47, true, (12929/125000)⟩⟩, ⟨.polynomial 21, [11, 83, 57], ⟨13, true, (154453/500000)⟩⟩, ⟨.polynomial 22, [12, 82, 13], ⟨39, true, (360461/1000000)⟩⟩, ⟨.polynomial 23, [87, 85, 19], ⟨15, true, (155713/500000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (155713/500000)⟩, ⟨39, true, (360461/1000000)⟩, ⟨13, true, (154453/500000)⟩, ⟨47, true, (12929/125000)⟩, ⟨257, true, (112879/1000000)⟩, ⟨569, true, (28911/200000)⟩, ⟨256, true, (144501/1000000)⟩, ⟨147, true, (89791/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [88, 84, 5], ⟨59, true, (66111/200000)⟩⟩, ⟨.polynomial 25, [80, 5, 63], ⟨235, true, (298879/1000000)⟩⟩, ⟨.polynomial 26, [18, 74, 62], ⟨123, true, (330501/1000000)⟩⟩, ⟨.polynomial 27, [9, 75, 23], ⟨125, true, (362927/1000000)⟩⟩, ⟨.polynomial 28, [66, 62, 15], ⟨359, true, (29783/100000)⟩⟩, ⟨.polynomial 29, [12, 58, 53], ⟨148, true, (182791/500000)⟩⟩, ⟨.polynomial 30, [100, 45], ⟨27, true, (95331/1000000)⟩⟩, ⟨.polynomial 31, [9, 47], ⟨37, true, (16403/125000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (16403/125000)⟩, ⟨27, true, (95331/1000000)⟩, ⟨148, true, (182791/500000)⟩, ⟨359, true, (29783/100000)⟩, ⟨125, true, (362927/1000000)⟩, ⟨123, true, (330501/1000000)⟩, ⟨235, true, (298879/1000000)⟩, ⟨59, true, (66111/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 39], ⟨237, true, (122023/1000000)⟩⟩, ⟨.polynomial 33, [9], ⟨13, true, (155713/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 79, 94, 106, 103, 8, 5], ⟨356, true, (68851/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [57, 77, 14, 3, 10, 6, 65], ⟨579, true, (145527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 74, 24, 4, 97, 31, 63], ⟨179, true, (177/1600)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 73, 99, 27, 103, 81, 70], ⟨456, true, (26283/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [58, 74, 100, 28, 13, 9, 65], ⟨569, true, (155497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [59, 75, 101, 29, 98, 73, 2], ⟨679, true, (122567/1000000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (122567/1000000)⟩, ⟨569, true, (155497/1000000)⟩, ⟨456, true, (26283/200000)⟩, ⟨179, true, (177/1600)⟩, ⟨579, true, (145527/1000000)⟩, ⟨356, true, (68851/200000)⟩, ⟨13, true, (155713/500000)⟩, ⟨237, true, (122023/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨679, true, (122567/1000000)⟩, ⟨569, true, (155497/1000000)⟩, ⟨456, true, (26283/200000)⟩, ⟨579, true, (145527/1000000)⟩, ⟨356, true, (68851/200000)⟩, ⟨13, true, (155713/500000)⟩, ⟨237, true, (122023/1000000)⟩, ⟨27, true, (95331/1000000)⟩, ⟨148, true, (182791/500000)⟩, ⟨125, true, (362927/1000000)⟩, ⟨123, true, (330501/1000000)⟩, ⟨235, true, (298879/1000000)⟩, ⟨39, true, (360461/1000000)⟩, ⟨257, true, (112879/1000000)⟩, ⟨256, true, (144501/1000000)⟩, ⟨147, true, (89791/500000)⟩, ⟨479, true, (12713/125000)⟩, ⟨137, true, (26639/200000)⟩, ⟨46, true, (95637/1000000)⟩, ⟨149, true, (104149/1000000)⟩, ⟨156, true, (62713/500000)⟩, ⟨146, true, (19129/125000)⟩, ⟨138, true, (1149/10000)⟩, ⟨25, true, (10557/50000)⟩, ⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨349, false, (408528037317/500000000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (237773221929/500000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨248, false, (32914841319/50000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨239, false, (752443/1000000)⟩, ⟨123, false, (658302598941/1000000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨59, false, (130285193577/200000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨349, true, (75789481917/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (337904770857/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 17, 20, 22, 23, 24, 26, 29, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 98, 100, 101, 102, 104, 106, 107, 109, 110, 112, 113, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [39, 20, 73, 74, 82, 11, 10], ⟨236, true, (155637/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [40, 21, 74, 75, 82, 69, 68], ⟨246, true, (226981/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [41, 22, 75, 76, 9, 15, 65], ⟨267, true, (123757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [41, 4, 74, 77, 80, 15], ⟨36, true, (15939/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [41, 62, 70, 10, 83, 0, 22], ⟨67, true, (24591/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [42, 63, 71, 11, 14, 60, 55], ⟨157, true, (216291/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [43, 64, 72, 12, 20, 10, 8], ⟨567, true, (40833/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 60, 71, 6, 72, 63, 26], ⟨469, true, (82643/500000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (82643/500000)⟩, ⟨567, true, (40833/250000)⟩, ⟨157, true, (216291/1000000)⟩, ⟨67, true, (24591/250000)⟩, ⟨36, true, (15939/125000)⟩, ⟨267, true, (123757/1000000)⟩, ⟨246, true, (226981/1000000)⟩, ⟨236, true, (155637/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 29, 72, 6, 77, 65, 30], ⟨368, true, (98681/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [39, 54, 70, 73, 79, 68, 65], ⟨346, true, (41707/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 26, 61, 68, 63, 31, 55], ⟨167, true, (99833/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [38, 5, 28, 65, 68, 60, 19], ⟨478, true, (121931/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [38, 15, 63, 66, 94, 35, 90], ⟨27, true, (131053/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [38, 57, 1, 28, 83, 23, 82], ⟨237, true, (154569/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [39, 58, 2, 29, 4, 67, 5], ⟨367, true, (31037/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 59, 61, 9, 92, 20, 91], ⟨37, true, (167489/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (167489/1000000)⟩, ⟨367, true, (31037/250000)⟩, ⟨237, true, (154569/1000000)⟩, ⟨27, true, (131053/1000000)⟩, ⟨478, true, (121931/1000000)⟩, ⟨167, true, (99833/1000000)⟩, ⟨346, true, (41707/125000)⟩, ⟨368, true, (98681/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [26, 46], ⟨239, true, (24821/100000)⟩⟩, ⟨.polynomial 35, [35, 88, 9], ⟨49, true, (353923/1000000)⟩⟩, ⟨.polynomial 36, [92, 89, 19], ⟨59, true, (341497/1000000)⟩⟩, ⟨.polynomial 37, [14, 90, 19], ⟨79, true, (313931/1000000)⟩⟩, ⟨.polynomial 38, [6, 86, 78], ⟨234, true, (340569/1000000)⟩⟩, ⟨.polynomial 39, [20, 85, 74], ⟨123, true, (341637/1000000)⟩⟩, ⟨.polynomial 40, [86, 19, 11], ⟨127, true, (31659/100000)⟩⟩, ⟨.polynomial 41, [77, 8, 16], ⟨356, true, (1189/3125)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (1189/3125)⟩, ⟨127, true, (31659/100000)⟩, ⟨123, true, (341637/1000000)⟩, ⟨234, true, (340569/1000000)⟩, ⟨79, true, (313931/1000000)⟩, ⟨59, true, (341497/1000000)⟩, ⟨49, true, (353923/1000000)⟩, ⟨239, true, (24821/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨356, true, (1189/3125)⟩, ⟨127, true, (31659/100000)⟩, ⟨123, true, (341637/1000000)⟩, ⟨234, true, (340569/1000000)⟩, ⟨79, true, (313931/1000000)⟩, ⟨59, true, (341497/1000000)⟩, ⟨49, true, (353923/1000000)⟩, ⟨239, true, (24821/100000)⟩, ⟨37, true, (167489/1000000)⟩, ⟨237, true, (154569/1000000)⟩, ⟨27, true, (131053/1000000)⟩, ⟨478, true, (121931/1000000)⟩, ⟨167, true, (99833/1000000)⟩, ⟨246, true, (226981/1000000)⟩, ⟨569, true, (155497/1000000)⟩, ⟨579, true, (145527/1000000)⟩, ⟨146, true, (19129/125000)⟩, ⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (237773221929/500000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨248, false, (32914841319/50000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨239, false, (752443/1000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨35, false, (876221/1000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (337904770857/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 22, 25, 27, 45, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [44, 41, 15], ⟨359, true, (331527/1000000)⟩⟩, ⟨.polynomial 0, [69, 6, 66, 65, 31], ⟨25, true, (218169/1000000)⟩⟩, ⟨.polynomial 1, [4, 48, 59, 50, 30], ⟨138, true, (123749/1000000)⟩⟩, ⟨.polynomial 43, [48, 61, 46, 8, 3, 62, 33], ⟨156, true, (141127/1000000)⟩⟩, ⟨.polynomial 13, [38, 7, 46, 59, 1, 58, 28], ⟨137, true, (143143/1000000)⟩⟩, ⟨.polynomial 44, [69, 57, 5, 71, 66, 7, 28], ⟨36, true, (141399/1000000)⟩⟩, ⟨.polynomial 45, [55, 7, 46, 15, 51, 60, 27], ⟨257, true, (123521/1000000)⟩⟩, ⟨.polynomial 14, [74, 51, 61, 71, 17, 56, 34], ⟨47, true, (108891/1000000)⟩⟩]
def state8 : List Endpoint := [⟨47, true, (108891/1000000)⟩, ⟨257, true, (123521/1000000)⟩, ⟨36, true, (141399/1000000)⟩, ⟨137, true, (143143/1000000)⟩, ⟨156, true, (141127/1000000)⟩, ⟨138, true, (123749/1000000)⟩, ⟨25, true, (218169/1000000)⟩, ⟨359, true, (331527/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [0, 7, 12, 57, 14, 52, 40], ⟨479, true, (123111/1000000)⟩⟩, ⟨.polynomial 16, [64, 53, 10, 58, 63, 54, 36], ⟨147, true, (37153/200000)⟩⟩, ⟨.polynomial 46, [78, 24, 17, 71, 75, 10, 40], ⟨256, true, (173799/1000000)⟩⟩, ⟨.polynomial 21, [5, 71, 54], ⟨13, true, (327399/1000000)⟩⟩, ⟨.polynomial 25, [21, 5, 56], ⟨235, true, (37109/100000)⟩⟩, ⟨.polynomial 27, [2, 65, 9], ⟨125, true, (203963/500000)⟩⟩, ⟨.polynomial 47, [61, 55, 5], ⟨349, true, (309111/1000000)⟩⟩, ⟨.polynomial 29, [5, 26, 49], ⟨148, true, (50087/125000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (50087/125000)⟩, ⟨349, true, (309111/1000000)⟩, ⟨125, true, (203963/500000)⟩, ⟨235, true, (37109/100000)⟩, ⟨13, true, (327399/1000000)⟩, ⟨256, true, (173799/1000000)⟩, ⟨147, true, (37153/200000)⟩, ⟨479, true, (123111/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [49, 63, 8, 24, 21, 15, 54], ⟨579, true, (38143/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 60, 77, 11, 79, 66, 57], ⟨456, true, (131453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [49, 61, 78, 12, 23, 17, 55], ⟨569, true, (161803/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 15, 79, 80, 87, 6, 21], ⟨236, true, (41853/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [49, 16, 80, 81, 30, 13, 21], ⟨267, true, (152411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [49, 68, 75, 30, 7, 66, 61], ⟨157, true, (27831/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [50, 69, 76, 31, 11, 22, 4], ⟨567, true, (34523/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 39, 75, 36, 80, 69, 20], ⟨368, true, (100977/1000000)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (100977/1000000)⟩, ⟨567, true, (34523/200000)⟩, ⟨157, true, (27831/125000)⟩, ⟨267, true, (152411/1000000)⟩, ⟨236, true, (41853/250000)⟩, ⟨569, true, (161803/1000000)⟩, ⟨456, true, (131453/1000000)⟩, ⟨579, true, (38143/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [46, 59, 74, 76, 27, 72, 9], ⟨346, true, (179653/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 3, 20, 69, 71, 64, 9], ⟨478, true, (62829/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [45, 9, 67, 70, 94, 24, 91], ⟨27, true, (131933/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [45, 61, 1, 17, 30, 29, 84], ⟨237, true, (165231/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [46, 62, 2, 18, 3, 71, 4], ⟨367, true, (127937/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [46, 63, 65, 7, 93, 17, 92], ⟨37, true, (169297/1000000)⟩⟩, ⟨.polynomial 34, [32, 52], ⟨239, true, (256573/1000000)⟩⟩, ⟨.polynomial 36, [92, 89, 12], ⟨59, true, (347803/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (347803/1000000)⟩, ⟨239, true, (256573/1000000)⟩, ⟨37, true, (169297/1000000)⟩, ⟨367, true, (127937/1000000)⟩, ⟨237, true, (165231/1000000)⟩, ⟨27, true, (131933/1000000)⟩, ⟨478, true, (62829/500000)⟩, ⟨346, true, (179653/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨59, true, (347803/1000000)⟩, ⟨239, true, (256573/1000000)⟩, ⟨37, true, (169297/1000000)⟩, ⟨367, true, (127937/1000000)⟩, ⟨237, true, (165231/1000000)⟩, ⟨27, true, (131933/1000000)⟩, ⟨478, true, (62829/500000)⟩, ⟨567, true, (34523/200000)⟩, ⟨267, true, (152411/1000000)⟩, ⟨236, true, (41853/250000)⟩, ⟨569, true, (161803/1000000)⟩, ⟨579, true, (38143/250000)⟩, ⟨167, true, (99833/1000000)⟩, ⟨246, true, (226981/1000000)⟩, ⟨146, true, (19129/125000)⟩, ⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (237773221929/500000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨239, false, (752443/1000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (337904770857/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 38, [4, 49, 42], ⟨234, true, (351231/1000000)⟩⟩, ⟨.polynomial 39, [10, 48, 39], ⟨123, true, (88353/250000)⟩⟩, ⟨.polynomial 40, [49, 10, 14], ⟨127, true, (86311/250000)⟩⟩, ⟨.polynomial 41, [42, 6, 10], ⟨356, true, (24597/62500)⟩⟩, ⟨.polynomial 42, [43, 40, 15], ⟨359, true, (84643/250000)⟩⟩, ⟨.polynomial 0, [68, 5, 65, 64, 32], ⟨25, true, (218879/1000000)⟩⟩, ⟨.polynomial 1, [4, 47, 58, 49, 31], ⟨138, true, (31353/250000)⟩⟩, ⟨.polynomial 43, [47, 60, 45, 7, 3, 61, 34], ⟨156, true, (143307/1000000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (143307/1000000)⟩, ⟨138, true, (31353/250000)⟩, ⟨25, true, (218879/1000000)⟩, ⟨359, true, (84643/250000)⟩, ⟨356, true, (24597/62500)⟩, ⟨127, true, (86311/250000)⟩, ⟨123, true, (88353/250000)⟩, ⟨234, true, (351231/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 44, [67, 55, 4, 69, 64, 6, 29], ⟨36, true, (144199/1000000)⟩⟩, ⟨.polynomial 45, [53, 6, 44, 13, 49, 58, 28], ⟨257, true, (1291/10000)⟩⟩, ⟨.polynomial 14, [72, 49, 59, 69, 15, 54, 34], ⟨47, true, (27259/250000)⟩⟩, ⟨.polynomial 16, [61, 50, 8, 55, 60, 51, 35], ⟨147, true, (190479/1000000)⟩⟩, ⟨.polynomial 46, [75, 22, 13, 68, 72, 8, 39], ⟨256, true, (8993/50000)⟩⟩, ⟨.polynomial 48, [12, 43, 63, 50, 11, 19, 32], ⟨278, true, (36611/250000)⟩⟩, ⟨.polynomial 21, [5, 69, 52], ⟨13, true, (330199/1000000)⟩⟩, ⟨.polynomial 25, [19, 5, 54], ⟨235, true, (387331/1000000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (387331/1000000)⟩, ⟨13, true, (330199/1000000)⟩, ⟨278, true, (36611/250000)⟩, ⟨256, true, (8993/50000)⟩, ⟨147, true, (190479/1000000)⟩, ⟨47, true, (27259/250000)⟩, ⟨257, true, (1291/10000)⟩, ⟨36, true, (144199/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 49, [65, 2, 22], ⟨248, true, (182551/500000)⟩⟩, ⟨.polynomial 27, [4, 64, 9], ⟨125, true, (416167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [47, 60, 7, 20, 18, 13, 51], ⟨579, true, (77129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [47, 57, 74, 10, 76, 63, 54], ⟨456, true, (65729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 58, 75, 11, 20, 15, 52], ⟨569, true, (163689/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [47, 13, 76, 77, 84, 5, 19], ⟨236, true, (17137/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [48, 14, 77, 78, 27, 12, 19], ⟨267, true, (40063/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [48, 65, 72, 27, 5, 63, 58], ⟨157, true, (55953/250000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (55953/250000)⟩, ⟨267, true, (40063/250000)⟩, ⟨236, true, (17137/100000)⟩, ⟨569, true, (163689/1000000)⟩, ⟨456, true, (65729/500000)⟩, ⟨579, true, (77129/500000)⟩, ⟨125, true, (416167/1000000)⟩, ⟨248, true, (182551/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 66, 73, 28, 11, 20, 4], ⟨567, true, (87661/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [49, 64, 15, 29, 8, 66, 59], ⟨478, true, (126631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 40, 73, 39, 78, 67, 19], ⟨368, true, (3169/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [44, 8, 63, 66, 90, 21, 87], ⟨27, true, (132021/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [44, 58, 2, 16, 27, 26, 80], ⟨237, true, (84429/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [44, 59, 60, 5, 88, 14, 87], ⟨37, true, (84807/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 60, 61, 6, 26, 68, 3], ⟨367, true, (129307/1000000)⟩⟩, ⟨.polynomial 34, [29, 51], ⟨239, true, (33177/125000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (33177/125000)⟩, ⟨367, true, (129307/1000000)⟩, ⟨37, true, (84807/500000)⟩, ⟨237, true, (84429/500000)⟩, ⟨27, true, (132021/1000000)⟩, ⟨368, true, (3169/31250)⟩, ⟨478, true, (126631/1000000)⟩, ⟨567, true, (87661/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨239, true, (33177/125000)⟩, ⟨367, true, (129307/1000000)⟩, ⟨37, true, (84807/500000)⟩, ⟨237, true, (84429/500000)⟩, ⟨27, true, (132021/1000000)⟩, ⟨478, true, (126631/1000000)⟩, ⟨567, true, (87661/500000)⟩, ⟨267, true, (40063/250000)⟩, ⟨236, true, (17137/100000)⟩, ⟨569, true, (163689/1000000)⟩, ⟨579, true, (77129/500000)⟩, ⟨167, true, (99833/1000000)⟩, ⟨246, true, (226981/1000000)⟩, ⟨146, true, (19129/125000)⟩, ⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (237773221929/500000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨239, false, (752443/1000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (337904770857/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [55, 52, 9], ⟨59, true, (349689/1000000)⟩⟩, ⟨.polynomial 38, [4, 49, 42], ⟨234, true, (177429/500000)⟩⟩, ⟨.polynomial 39, [10, 48, 39], ⟨123, true, (35737/100000)⟩⟩, ⟨.polynomial 40, [49, 10, 14], ⟨127, true, (70617/200000)⟩⟩, ⟨.polynomial 41, [42, 5, 10], ⟨356, true, (397629/1000000)⟩⟩, ⟨.polynomial 42, [43, 40, 15], ⟨359, true, (170129/500000)⟩⟩, ⟨.polynomial 0, [68, 5, 65, 64, 32], ⟨25, true, (219091/1000000)⟩⟩, ⟨.polynomial 1, [4, 47, 58, 49, 31], ⟨138, true, (125971/1000000)⟩⟩]
def state16 : List Endpoint := [⟨138, true, (125971/1000000)⟩, ⟨25, true, (219091/1000000)⟩, ⟨359, true, (170129/500000)⟩, ⟨356, true, (397629/1000000)⟩, ⟨127, true, (70617/200000)⟩, ⟨123, true, (35737/100000)⟩, ⟨234, true, (177429/500000)⟩, ⟨59, true, (349689/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [47, 60, 45, 7, 3, 61, 34], ⟨156, true, (71989/500000)⟩⟩, ⟨.polynomial 44, [67, 55, 4, 69, 64, 6, 29], ⟨36, true, (29021/200000)⟩⟩, ⟨.polynomial 45, [53, 6, 44, 13, 49, 58, 28], ⟨257, true, (16341/125000)⟩⟩, ⟨.polynomial 14, [72, 49, 59, 69, 15, 54, 34], ⟨47, true, (109051/1000000)⟩⟩, ⟨.polynomial 16, [61, 50, 8, 55, 60, 51, 35], ⟨147, true, (191769/1000000)⟩⟩, ⟨.polynomial 46, [75, 22, 13, 68, 72, 8, 39], ⟨256, true, (91221/500000)⟩⟩, ⟨.polynomial 48, [12, 43, 63, 50, 11, 19, 32], ⟨278, true, (36949/250000)⟩⟩, ⟨.polynomial 21, [5, 69, 52], ⟨13, true, (66221/200000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (66221/200000)⟩, ⟨278, true, (36949/250000)⟩, ⟨256, true, (91221/500000)⟩, ⟨147, true, (191769/1000000)⟩, ⟨47, true, (109051/1000000)⟩, ⟨257, true, (16341/125000)⟩, ⟨36, true, (29021/200000)⟩, ⟨156, true, (71989/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 25, [19, 5, 54], ⟨235, true, (196293/500000)⟩⟩, ⟨.polynomial 49, [65, 2, 22], ⟨248, true, (367427/1000000)⟩⟩, ⟨.polynomial 27, [4, 64, 9], ⟨125, true, (20971/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [47, 60, 7, 21, 18, 13, 51], ⟨579, true, (154699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [47, 57, 74, 10, 76, 63, 54], ⟨456, true, (6573/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 58, 75, 11, 20, 15, 52], ⟨569, true, (82097/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [47, 13, 76, 77, 84, 5, 19], ⟨236, true, (2698/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [48, 14, 77, 78, 27, 12, 19], ⟨267, true, (20303/125000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (20303/125000)⟩, ⟨236, true, (2698/15625)⟩, ⟨569, true, (82097/500000)⟩, ⟨456, true, (6573/50000)⟩, ⟨579, true, (154699/1000000)⟩, ⟨125, true, (20971/50000)⟩, ⟨248, true, (367427/1000000)⟩, ⟨235, true, (196293/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [48, 65, 72, 27, 5, 63, 58], ⟨157, true, (14017/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 66, 73, 28, 11, 20, 4], ⟨567, true, (22033/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [49, 64, 15, 29, 8, 66, 59], ⟨478, true, (63459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 40, 73, 39, 78, 67, 19], ⟨368, true, (50777/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [44, 8, 63, 66, 90, 21, 87], ⟨27, true, (8253/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [44, 58, 2, 16, 27, 26, 80], ⟨237, true, (6803/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [44, 59, 60, 5, 88, 14, 87], ⟨37, true, (169717/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 60, 61, 6, 26, 68, 3], ⟨367, true, (129813/1000000)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (129813/1000000)⟩, ⟨37, true, (169717/1000000)⟩, ⟨237, true, (6803/40000)⟩, ⟨27, true, (8253/62500)⟩, ⟨368, true, (50777/500000)⟩, ⟨478, true, (63459/500000)⟩, ⟨567, true, (22033/125000)⟩, ⟨157, true, (14017/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨367, true, (129813/1000000)⟩, ⟨37, true, (169717/1000000)⟩, ⟨237, true, (6803/40000)⟩, ⟨27, true, (8253/62500)⟩, ⟨478, true, (63459/500000)⟩, ⟨567, true, (22033/125000)⟩, ⟨267, true, (20303/125000)⟩, ⟨236, true, (2698/15625)⟩, ⟨569, true, (82097/500000)⟩, ⟨579, true, (154699/1000000)⟩, ⟨123, true, (35737/100000)⟩, ⟨167, true, (99833/1000000)⟩, ⟨246, true, (226981/1000000)⟩, ⟨146, true, (19129/125000)⟩, ⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (237773221929/500000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨239, false, (752443/1000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (337904770857/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (11004519949/62500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5433953627/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 5, 6, 8, 9, 10, 12, 29, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [10, 19], ⟨239, true, (268389/1000000)⟩⟩, ⟨.polynomial 36, [56, 53, 9], ⟨59, true, (175097/500000)⟩⟩, ⟨.polynomial 38, [4, 50, 43], ⟨234, true, (14243/40000)⟩⟩, ⟨.polynomial 39, [10, 49, 40], ⟨123, true, (22417/62500)⟩⟩, ⟨.polynomial 40, [50, 10, 15], ⟨127, true, (355257/1000000)⟩⟩, ⟨.polynomial 41, [43, 5, 10], ⟨356, true, (399077/1000000)⟩⟩, ⟨.polynomial 42, [44, 41, 15], ⟨359, true, (340699/1000000)⟩⟩, ⟨.polynomial 0, [69, 5, 66, 65, 33], ⟨25, true, (54787/250000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (54787/250000)⟩, ⟨359, true, (340699/1000000)⟩, ⟨356, true, (399077/1000000)⟩, ⟨127, true, (355257/1000000)⟩, ⟨123, true, (22417/62500)⟩, ⟨234, true, (14243/40000)⟩, ⟨59, true, (175097/500000)⟩, ⟨239, true, (268389/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 1, [4, 48, 59, 50, 32], ⟨138, true, (25231/200000)⟩⟩, ⟨.polynomial 43, [48, 61, 46, 7, 3, 62, 35], ⟨156, true, (144197/1000000)⟩⟩, ⟨.polynomial 44, [68, 56, 4, 70, 65, 6, 30], ⟨36, true, (72707/500000)⟩⟩, ⟨.polynomial 45, [54, 6, 45, 13, 50, 59, 29], ⟨257, true, (131209/1000000)⟩⟩, ⟨.polynomial 14, [73, 50, 60, 70, 15, 55, 35], ⟨47, true, (21811/200000)⟩⟩, ⟨.polynomial 16, [62, 51, 8, 56, 61, 52, 36], ⟨147, true, (96063/500000)⟩⟩, ⟨.polynomial 46, [76, 22, 13, 69, 73, 8, 40], ⟨256, true, (91661/500000)⟩⟩, ⟨.polynomial 48, [12, 44, 64, 51, 11, 19, 33], ⟨278, true, (148231/1000000)⟩⟩]
def state21 : List Endpoint := [⟨278, true, (148231/1000000)⟩, ⟨256, true, (91661/500000)⟩, ⟨147, true, (96063/500000)⟩, ⟨47, true, (21811/200000)⟩, ⟨257, true, (131209/1000000)⟩, ⟨36, true, (72707/500000)⟩, ⟨156, true, (144197/1000000)⟩, ⟨138, true, (25231/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 21, [5, 70, 53], ⟨13, true, (165707/500000)⟩⟩, ⟨.polynomial 25, [19, 5, 55], ⟨235, true, (98571/250000)⟩⟩, ⟨.polynomial 49, [66, 2, 22], ⟨248, true, (368149/1000000)⟩⟩, ⟨.polynomial 27, [4, 65, 9], ⟨125, true, (420519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [48, 61, 7, 21, 18, 13, 52], ⟨579, true, (30963/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 58, 75, 10, 77, 64, 55], ⟨456, true, (131461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [49, 59, 76, 11, 20, 15, 53], ⟨569, true, (20541/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 13, 77, 78, 85, 5, 19], ⟨236, true, (21637/125000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (21637/125000)⟩, ⟨569, true, (20541/125000)⟩, ⟨456, true, (131461/1000000)⟩, ⟨579, true, (30963/200000)⟩, ⟨125, true, (420519/1000000)⟩, ⟨248, true, (368149/1000000)⟩, ⟨235, true, (98571/250000)⟩, ⟨13, true, (165707/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [49, 14, 78, 79, 27, 12, 19], ⟨267, true, (40761/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [49, 66, 73, 27, 5, 64, 59], ⟨157, true, (224427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [50, 67, 74, 28, 11, 20, 4], ⟨567, true, (88297/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [50, 65, 15, 29, 8, 67, 60], ⟨478, true, (127007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 41, 74, 40, 79, 68, 19], ⟨368, true, (101601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [45, 8, 64, 67, 91, 21, 88], ⟨27, true, (26411/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [45, 59, 2, 16, 27, 26, 81], ⟨237, true, (170477/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [45, 60, 61, 5, 89, 14, 88], ⟨37, true, (21219/125000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (21219/125000)⟩, ⟨237, true, (170477/1000000)⟩, ⟨27, true, (26411/200000)⟩, ⟨368, true, (101601/1000000)⟩, ⟨478, true, (127007/1000000)⟩, ⟨567, true, (88297/500000)⟩, ⟨157, true, (224427/1000000)⟩, ⟨267, true, (40761/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨37, true, (21219/125000)⟩, ⟨237, true, (170477/1000000)⟩, ⟨27, true, (26411/200000)⟩, ⟨368, true, (101601/1000000)⟩, ⟨478, true, (127007/1000000)⟩, ⟨567, true, (88297/500000)⟩, ⟨157, true, (224427/1000000)⟩, ⟨267, true, (40761/250000)⟩, ⟨236, true, (21637/125000)⟩, ⟨569, true, (20541/125000)⟩, ⟨456, true, (131461/1000000)⟩, ⟨579, true, (30963/200000)⟩, ⟨356, true, (399077/1000000)⟩, ⟨123, true, (22417/62500)⟩, ⟨167, true, (99833/1000000)⟩, ⟨146, true, (19129/125000)⟩, ⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (237773221929/500000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨239, false, (752443/1000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (337904770857/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 28, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [16, 31, 32, 6, 12, 39, 3], ⟨367, true, (16249/125000)⟩⟩, ⟨.polynomial 34, [14, 22], ⟨239, true, (269367/1000000)⟩⟩, ⟨.polynomial 36, [59, 56, 11], ⟨59, true, (43791/125000)⟩⟩, ⟨.polynomial 38, [4, 53, 46], ⟨234, true, (356477/1000000)⟩⟩, ⟨.polynomial 39, [12, 52, 43], ⟨123, true, (44887/125000)⟩⟩, ⟨.polynomial 40, [53, 12, 19], ⟨127, true, (355877/1000000)⟩⟩, ⟨.polynomial 41, [46, 5, 11], ⟨356, true, (199793/500000)⟩⟩, ⟨.polynomial 42, [47, 44, 18], ⟨359, true, (68163/200000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (68163/200000)⟩, ⟨356, true, (199793/500000)⟩, ⟨127, true, (355877/1000000)⟩, ⟨123, true, (44887/125000)⟩, ⟨234, true, (356477/1000000)⟩, ⟨59, true, (43791/125000)⟩, ⟨239, true, (269367/1000000)⟩, ⟨367, true, (16249/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [70, 5, 68, 67, 36], ⟨25, true, (219163/1000000)⟩⟩, ⟨.polynomial 50, [71, 58, 69, 5, 33], ⟨24, true, (173943/1000000)⟩⟩, ⟨.polynomial 1, [5, 52, 63, 54, 36], ⟨138, true, (25243/200000)⟩⟩, ⟨.polynomial 43, [52, 65, 50, 8, 4, 66, 39], ⟨156, true, (14427/100000)⟩⟩, ⟨.polynomial 44, [71, 60, 5, 73, 69, 7, 34], ⟨36, true, (1819/12500)⟩⟩, ⟨.polynomial 45, [58, 7, 49, 14, 54, 63, 33], ⟨257, true, (26271/200000)⟩⟩, ⟨.polynomial 14, [4, 54, 64, 73, 16, 59, 39], ⟨47, true, (109063/1000000)⟩⟩, ⟨.polynomial 16, [66, 55, 9, 60, 65, 56, 40], ⟨147, true, (48057/250000)⟩⟩]
def state25 : List Endpoint := [⟨147, true, (48057/250000)⟩, ⟨47, true, (109063/1000000)⟩, ⟨257, true, (26271/200000)⟩, ⟨36, true, (1819/12500)⟩, ⟨156, true, (14427/100000)⟩, ⟨138, true, (25243/200000)⟩, ⟨24, true, (173943/1000000)⟩, ⟨25, true, (219163/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [78, 25, 14, 73, 76, 9, 44], ⟨256, true, (183619/1000000)⟩⟩, ⟨.polynomial 48, [13, 48, 68, 55, 12, 21, 37], ⟨278, true, (37093/250000)⟩⟩, ⟨.polynomial 21, [5, 74, 57], ⟨13, true, (1036/3125)⟩⟩, ⟨.polynomial 25, [20, 5, 59], ⟨235, true, (24677/62500)⟩⟩, ⟨.polynomial 49, [70, 2, 24], ⟨248, true, (368379/1000000)⟩⟩, ⟨.polynomial 27, [4, 69, 9], ⟨125, true, (420889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [52, 65, 7, 22, 19, 14, 56], ⟨579, true, (4839/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [52, 62, 79, 10, 20, 15, 56], ⟨569, true, (164363/1000000)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (164363/1000000)⟩, ⟨579, true, (4839/31250)⟩, ⟨125, true, (420889/1000000)⟩, ⟨248, true, (368379/1000000)⟩, ⟨235, true, (24677/62500)⟩, ⟨13, true, (1036/3125)⟩, ⟨278, true, (37093/250000)⟩, ⟨256, true, (183619/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [51, 12, 80, 81, 86, 4, 19], ⟨236, true, (173233/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [52, 13, 81, 82, 15, 77, 76], ⟨246, true, (113511/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [53, 14, 82, 83, 28, 12, 20], ⟨267, true, (163227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [53, 70, 77, 28, 5, 68, 63], ⟨157, true, (224479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [54, 71, 78, 29, 11, 21, 38], ⟨567, true, (44177/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [54, 69, 15, 30, 8, 71, 64], ⟨478, true, (31759/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 45, 78, 4, 83, 72, 19], ⟨368, true, (50809/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [49, 8, 68, 71, 93, 22, 91], ⟨27, true, (132057/1000000)⟩⟩]
def state27 : List Endpoint := [⟨27, true, (132057/1000000)⟩, ⟨368, true, (50809/500000)⟩, ⟨478, true, (31759/250000)⟩, ⟨567, true, (44177/250000)⟩, ⟨157, true, (224479/1000000)⟩, ⟨267, true, (163227/1000000)⟩, ⟨246, true, (113511/500000)⟩, ⟨236, true, (173233/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [49, 63, 2, 16, 28, 27, 85], ⟨237, true, (170609/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [49, 64, 65, 5, 92, 14, 91], ⟨37, true, (42441/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [50, 65, 66, 6, 27, 73, 3], ⟨367, true, (65027/500000)⟩⟩, ⟨.polynomial 34, [30, 56], ⟨239, true, (53937/200000)⟩⟩, ⟨.polynomial 36, [93, 90, 12], ⟨59, true, (350363/1000000)⟩⟩, ⟨.polynomial 38, [4, 87, 80], ⟨234, true, (356609/1000000)⟩⟩, ⟨.polynomial 39, [13, 86, 77], ⟨123, true, (359233/1000000)⟩⟩, ⟨.polynomial 40, [87, 12, 53], ⟨127, true, (17803/50000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (17803/50000)⟩, ⟨123, true, (359233/1000000)⟩, ⟨234, true, (356609/1000000)⟩, ⟨59, true, (350363/1000000)⟩, ⟨239, true, (53937/200000)⟩, ⟨367, true, (65027/500000)⟩, ⟨37, true, (42441/250000)⟩, ⟨237, true, (170609/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨127, true, (17803/50000)⟩, ⟨123, true, (359233/1000000)⟩, ⟨234, true, (356609/1000000)⟩, ⟨59, true, (350363/1000000)⟩, ⟨239, true, (53937/200000)⟩, ⟨367, true, (65027/500000)⟩, ⟨37, true, (42441/250000)⟩, ⟨237, true, (170609/1000000)⟩, ⟨27, true, (132057/1000000)⟩, ⟨478, true, (31759/250000)⟩, ⟨567, true, (44177/250000)⟩, ⟨569, true, (164363/1000000)⟩, ⟨579, true, (4839/31250)⟩, ⟨456, true, (131461/1000000)⟩, ⟨167, true, (99833/1000000)⟩, ⟨146, true, (19129/125000)⟩, ⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨129, false, (237773221929/500000000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨239, false, (752443/1000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (337904770857/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 16, 17, 50, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [40, 5, 10], ⟨356, true, (199881/500000)⟩⟩, ⟨.polynomial 42, [41, 38, 13], ⟨359, true, (21303/62500)⟩⟩, ⟨.polynomial 50, [64, 51, 62, 4, 26], ⟨24, true, (173991/1000000)⟩⟩, ⟨.polynomial 1, [4, 45, 56, 47, 29], ⟨138, true, (63117/500000)⟩⟩, ⟨.polynomial 43, [45, 58, 43, 7, 3, 59, 32], ⟨156, true, (144293/1000000)⟩⟩, ⟨.polynomial 44, [64, 53, 4, 66, 62, 6, 27], ⟨36, true, (29111/200000)⟩⟩, ⟨.polynomial 45, [51, 6, 42, 13, 47, 56, 26], ⟨257, true, (131399/1000000)⟩⟩, ⟨.polynomial 14, [4, 47, 57, 66, 15, 52, 32], ⟨47, true, (109069/1000000)⟩⟩]
def state29 : List Endpoint := [⟨47, true, (109069/1000000)⟩, ⟨257, true, (131399/1000000)⟩, ⟨36, true, (29111/200000)⟩, ⟨156, true, (144293/1000000)⟩, ⟨138, true, (63117/500000)⟩, ⟨24, true, (173991/1000000)⟩, ⟨359, true, (21303/62500)⟩, ⟨356, true, (199881/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 16, [59, 48, 8, 53, 58, 49, 33], ⟨147, true, (96129/500000)⟩⟩, ⟨.polynomial 46, [71, 20, 13, 66, 69, 8, 37], ⟨256, true, (91859/500000)⟩⟩, ⟨.polynomial 48, [12, 41, 61, 48, 11, 19, 30], ⟨278, true, (74209/500000)⟩⟩, ⟨.polynomial 21, [5, 67, 50], ⟨13, true, (66311/200000)⟩⟩, ⟨.polynomial 25, [19, 5, 52], ⟨235, true, (6172/15625)⟩⟩, ⟨.polynomial 49, [63, 2, 22], ⟨248, true, (184227/500000)⟩⟩, ⟨.polynomial 27, [4, 62, 9], ⟨125, true, (421011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [45, 58, 7, 21, 18, 13, 49], ⟨579, true, (77429/500000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (77429/500000)⟩, ⟨125, true, (421011/1000000)⟩, ⟨248, true, (184227/500000)⟩, ⟨235, true, (6172/15625)⟩, ⟨13, true, (66311/200000)⟩, ⟨278, true, (74209/500000)⟩, ⟨256, true, (91859/500000)⟩, ⟨147, true, (96129/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [45, 55, 72, 10, 19, 14, 49], ⟨569, true, (164373/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [44, 12, 73, 74, 79, 4, 18], ⟨236, true, (173277/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [45, 13, 74, 75, 15, 70, 69], ⟨246, true, (14191/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [46, 14, 75, 76, 27, 12, 19], ⟨267, true, (163281/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [46, 63, 70, 27, 5, 61, 56], ⟨157, true, (224497/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [47, 64, 71, 28, 11, 20, 34], ⟨567, true, (176747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [47, 62, 15, 29, 8, 64, 57], ⟨478, true, (25409/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 38, 71, 4, 76, 65, 19], ⟨368, true, (813/8000)⟩⟩]
def state31 : List Endpoint := [⟨368, true, (813/8000)⟩, ⟨478, true, (25409/200000)⟩, ⟨567, true, (176747/1000000)⟩, ⟨157, true, (224497/1000000)⟩, ⟨267, true, (163281/1000000)⟩, ⟨246, true, (14191/62500)⟩, ⟨236, true, (173277/1000000)⟩, ⟨569, true, (164373/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [41, 55, 1, 15, 26, 25, 77], ⟨237, true, (42663/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [41, 56, 57, 4, 84, 13, 83], ⟨37, true, (21221/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 57, 58, 5, 25, 65, 2], ⟨367, true, (32519/250000)⟩⟩, ⟨.polynomial 34, [28, 48], ⟨239, true, (67447/250000)⟩⟩, ⟨.polynomial 36, [85, 82, 11], ⟨59, true, (350373/1000000)⟩⟩, ⟨.polynomial 38, [4, 79, 72], ⟨234, true, (89163/250000)⟩⟩, ⟨.polynomial 39, [12, 78, 69], ⟨123, true, (359277/1000000)⟩⟩, ⟨.polynomial 40, [79, 11, 45], ⟨127, true, (178057/500000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (178057/500000)⟩, ⟨123, true, (359277/1000000)⟩, ⟨234, true, (89163/250000)⟩, ⟨59, true, (350373/1000000)⟩, ⟨239, true, (67447/250000)⟩, ⟨367, true, (32519/250000)⟩, ⟨37, true, (21221/125000)⟩, ⟨237, true, (42663/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨127, true, (178057/500000)⟩, ⟨123, true, (359277/1000000)⟩, ⟨234, true, (89163/250000)⟩, ⟨59, true, (350373/1000000)⟩, ⟨239, true, (67447/250000)⟩, ⟨367, true, (32519/250000)⟩, ⟨37, true, (21221/125000)⟩, ⟨237, true, (42663/250000)⟩, ⟨478, true, (25409/200000)⟩, ⟨567, true, (176747/1000000)⟩, ⟨569, true, (164373/1000000)⟩, ⟨579, true, (77429/500000)⟩, ⟨27, true, (132057/1000000)⟩, ⟨456, true, (131461/1000000)⟩, ⟨167, true, (99833/1000000)⟩, ⟨146, true, (19129/125000)⟩, ⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨124, false, (874887/1000000)⟩, ⟨239, false, (752443/1000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨234, false, (658302598941/1000000000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨34, false, (51495480051/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (267161981249/500000000000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (337904770857/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨245, true, (43672370377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 15, 16, 40, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [39, 5, 9], ⟨356, true, (399823/1000000)⟩⟩, ⟨.polynomial 42, [40, 37, 12], ⟨359, true, (170429/500000)⟩⟩, ⟨.polynomial 0, [62, 5, 60, 59, 29], ⟨25, true, (6849/31250)⟩⟩, ⟨.polynomial 50, [63, 51, 61, 5, 26], ⟨24, true, (174007/1000000)⟩⟩, ⟨.polynomial 1, [5, 45, 56, 47, 29], ⟨138, true, (126241/1000000)⟩⟩, ⟨.polynomial 43, [45, 58, 43, 8, 4, 59, 32], ⟨156, true, (144301/1000000)⟩⟩, ⟨.polynomial 44, [63, 53, 5, 65, 62, 7, 27], ⟨36, true, (145567/1000000)⟩⟩, ⟨.polynomial 45, [51, 7, 42, 14, 47, 56, 27], ⟨257, true, (131413/1000000)⟩⟩]
def state33 : List Endpoint := [⟨257, true, (131413/1000000)⟩, ⟨36, true, (145567/1000000)⟩, ⟨156, true, (144301/1000000)⟩, ⟨138, true, (126241/1000000)⟩, ⟨24, true, (174007/1000000)⟩, ⟨25, true, (6849/31250)⟩, ⟨359, true, (170429/500000)⟩, ⟨356, true, (399823/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 14, [4, 47, 57, 65, 20, 52, 32], ⟨47, true, (109071/1000000)⟩⟩, ⟨.polynomial 16, [59, 48, 9, 53, 58, 49, 33], ⟨147, true, (192267/1000000)⟩⟩, ⟨.polynomial 46, [70, 20, 14, 66, 68, 9, 37], ⟨256, true, (183751/1000000)⟩⟩, ⟨.polynomial 48, [13, 41, 61, 48, 12, 19, 31], ⟨278, true, (148433/1000000)⟩⟩, ⟨.polynomial 25, [19, 4, 51], ⟨235, true, (79013/200000)⟩⟩, ⟨.polynomial 49, [62, 1, 21], ⟨248, true, (184239/500000)⟩⟩, ⟨.polynomial 27, [3, 61, 8], ⟨125, true, (105263/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [44, 57, 6, 21, 18, 13, 48], ⟨579, true, (154861/1000000)⟩⟩]
def state34 : List Endpoint := [⟨579, true, (154861/1000000)⟩, ⟨125, true, (105263/250000)⟩, ⟨248, true, (184239/500000)⟩, ⟨235, true, (79013/200000)⟩, ⟨278, true, (148433/1000000)⟩, ⟨256, true, (183751/1000000)⟩, ⟨147, true, (192267/1000000)⟩, ⟨47, true, (109071/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [44, 54, 71, 9, 19, 14, 48], ⟨569, true, (263/1600)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [43, 11, 72, 73, 77, 4, 18], ⟨236, true, (173291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [44, 12, 73, 74, 14, 69, 68], ⟨246, true, (56767/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [45, 13, 74, 75, 31, 11, 19], ⟨267, true, (81649/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [45, 62, 69, 27, 5, 60, 55], ⟨157, true, (112251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [46, 63, 70, 28, 10, 20, 34], ⟨567, true, (4419/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [46, 61, 14, 29, 8, 63, 56], ⟨478, true, (15881/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 38, 70, 4, 75, 64, 18], ⟨368, true, (101627/1000000)⟩⟩]
def state35 : List Endpoint := [⟨368, true, (101627/1000000)⟩, ⟨478, true, (15881/125000)⟩, ⟨567, true, (4419/25000)⟩, ⟨157, true, (112251/500000)⟩, ⟨267, true, (81649/500000)⟩, ⟨246, true, (56767/250000)⟩, ⟨236, true, (173291/1000000)⟩, ⟨569, true, (263/1600)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨368, true, (101627/1000000)⟩, ⟨478, true, (15881/125000)⟩, ⟨567, true, (4419/25000)⟩, ⟨157, true, (112251/500000)⟩, ⟨267, true, (81649/500000)⟩, ⟨236, true, (173291/1000000)⟩, ⟨569, true, (263/1600)⟩, ⟨579, true, (154861/1000000)⟩, ⟨147, true, (192267/1000000)⟩, ⟨25, true, (6849/31250)⟩, ⟨356, true, (399823/1000000)⟩, ⟨123, true, (359277/1000000)⟩, ⟨234, true, (89163/250000)⟩, ⟨167, true, (99833/1000000)⟩, ⟨158, false, (16433482303/20000000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨359, false, (148659/200000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨125, false, (206327629623/250000000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨15, false, (65829607509/100000000000)⟩, ⟨39, false, (413404572073/500000000000)⟩, ⟨13, false, (65829607509/100000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125113/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 14, 21, 23, 25, 26, 38, 40, 41, 42, 43, 44, 45, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [16, 7, 29, 32, 50, 9, 48], ⟨27, true, (66029/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [16, 25, 2, 9, 13, 12, 43], ⟨237, true, (34133/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [16, 26, 27, 5, 12, 33, 2], ⟨367, true, (32521/250000)⟩⟩, ⟨.polynomial 36, [49, 46, 9], ⟨59, true, (2803/8000)⟩⟩, ⟨.polynomial 38, [2, 44, 39], ⟨234, true, (71333/200000)⟩⟩, ⟨.polynomial 39, [10, 44, 36], ⟨123, true, (359291/1000000)⟩⟩, ⟨.polynomial 40, [45, 10, 19], ⟨127, true, (356131/1000000)⟩⟩, ⟨.polynomial 41, [39, 4, 9], ⟨356, true, (99961/250000)⟩⟩]
def state36 : List Endpoint := [⟨356, true, (99961/250000)⟩, ⟨127, true, (356131/1000000)⟩, ⟨123, true, (359291/1000000)⟩, ⟨234, true, (71333/200000)⟩, ⟨59, true, (2803/8000)⟩, ⟨367, true, (32521/250000)⟩, ⟨237, true, (34133/200000)⟩, ⟨27, true, (66029/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [40, 37, 15], ⟨359, true, (340861/1000000)⟩⟩, ⟨.polynomial 43, [42, 52, 40, 5, 1, 53, 31], ⟨156, true, (9019/62500)⟩⟩, ⟨.polynomial 44, [57, 49, 2, 59, 56, 4, 29], ⟨36, true, (145571/1000000)⟩⟩, ⟨.polynomial 45, [47, 4, 39, 9, 44, 51, 29], ⟨257, true, (131417/1000000)⟩⟩, ⟨.polynomial 16, [53, 44, 5, 48, 52, 45, 32], ⟨147, true, (19227/100000)⟩⟩, ⟨.polynomial 48, [8, 37, 54, 43, 7, 14, 31], ⟨278, true, (148437/1000000)⟩⟩, ⟨.polynomial 21, [3, 59, 45], ⟨13, true, (331571/1000000)⟩⟩, ⟨.polynomial 23, [61, 60, 5], ⟨15, true, (5161/15625)⟩⟩]
def state37 : List Endpoint := [⟨15, true, (5161/15625)⟩, ⟨13, true, (331571/1000000)⟩, ⟨278, true, (148437/1000000)⟩, ⟨147, true, (19227/100000)⟩, ⟨257, true, (131417/1000000)⟩, ⟨36, true, (145571/1000000)⟩, ⟨156, true, (9019/62500)⟩, ⟨359, true, (340861/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [14, 4, 48], ⟨235, true, (197541/500000)⟩⟩, ⟨.polynomial 49, [57, 3, 18], ⟨248, true, (73697/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [41, 49, 63, 7, 14, 9, 44], ⟨569, true, (20547/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [40, 9, 64, 65, 69, 2, 13], ⟨236, true, (10831/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [41, 10, 65, 66, 19, 8, 13], ⟨267, true, (163303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [41, 53, 9, 19, 3, 55, 48], ⟨478, true, (127049/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [37, 46, 0, 9, 17, 16, 64], ⟨237, true, (17067/100000)⟩⟩, ⟨.polynomial 36, [69, 66, 4], ⟨59, true, (43797/125000)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (43797/125000)⟩, ⟨237, true, (17067/100000)⟩, ⟨478, true, (127049/1000000)⟩, ⟨267, true, (163303/1000000)⟩, ⟨236, true, (10831/62500)⟩, ⟨569, true, (20547/125000)⟩, ⟨248, true, (73697/200000)⟩, ⟨235, true, (197541/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨59, true, (43797/125000)⟩, ⟨237, true, (17067/100000)⟩, ⟨478, true, (127049/1000000)⟩, ⟨267, true, (163303/1000000)⟩, ⟨236, true, (10831/62500)⟩, ⟨15, true, (5161/15625)⟩, ⟨13, true, (331571/1000000)⟩, ⟨167, true, (99833/1000000)⟩, ⟨148, false, (75129/100000)⟩, ⟨135, false, (876221/1000000)⟩, ⟨134, false, (874887/1000000)⟩, ⟨235, false, (752443/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133177/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (123779/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (54891678409/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (133177/250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 8, 9, 37, 39, 41, 42, 44, 48, 49, 50, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 74] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [1, 25, 20], ⟨234, true, (35667/100000)⟩⟩, ⟨.polynomial 39, [5, 25, 17], ⟨123, true, (5614/15625)⟩⟩, ⟨.polynomial 40, [26, 5, 9], ⟨127, true, (44517/125000)⟩⟩, ⟨.polynomial 16, [29, 20, 0, 24, 28, 21, 14], ⟨147, true, (192271/1000000)⟩⟩, ⟨.polynomial 51, [34, 16, 9, 19, 10, 17, 13], ⟨78, true, (12679/100000)⟩⟩, ⟨.polynomial 48, [4, 17, 31, 20, 3, 7, 15], ⟨278, true, (148439/1000000)⟩⟩, ⟨.polynomial 49, [31, 0, 8], ⟨248, true, (46061/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [15, 19, 9, 3, 6, 5, 34], ⟨237, true, (170671/1000000)⟩⟩]
def state39 : List Endpoint := [⟨237, true, (170671/1000000)⟩, ⟨248, true, (46061/125000)⟩, ⟨278, true, (148439/1000000)⟩, ⟨78, true, (12679/100000)⟩, ⟨147, true, (192271/1000000)⟩, ⟨127, true, (44517/125000)⟩, ⟨123, true, (5614/15625)⟩, ⟨234, true, (35667/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-35667/100000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-5614/15625),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-46061/125000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-170671/1000000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-12679/100000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-43797/125000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨234, true, (35667/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((35667/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (5614/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((5614/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (46061/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((46061/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (170671/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((170671/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (12679/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((12679/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation21.terms (by simpa [CoordinateRelation21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (43797/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((43797/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((123627/1000000),(462361/1000000)), ((30971/250000),(465177/1000000)), ((136053/250000),(219029/250000)), ((136053/250000),(874313/1000000)), ((136053/250000),(219029/250000)), ((282951/500000),(874313/1000000)), ((30971/250000),(94839/250000)), ((353693/1000000),(322267/500000)), ((24059/50000),(195779/250000)), ((250417/1000000),(551753/1000000)), ((357513/500000),1), ((123627/1000000),(56717/125000)), ((27237/200000),(238157/500000)), ((739529/1000000),1)]

def box0 : Box := [((123597/1000000),(463191/1000000)), ((61889/500000),(58193/125000)), ((106891/200000),(876221/1000000)), ((272069/500000),(874887/1000000)), ((133177/250000),(876221/1000000)), ((565747/1000000),(437197/500000)), ((61889/500000),(95227/250000)), ((176769/500000),(16129/25000)), ((28223/62500),(783221/1000000)), ((110577/500000),(552301/1000000)), ((353261/500000),1), ((123597/1000000),(227173/500000)), ((135813/1000000),(476439/1000000)), ((368881/500000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(234273/500000)⟩, ⟨1,1,false,(58193/125000)⟩, ⟨1,2,true,(106891/200000)⟩, ⟨2,3,true,(272069/500000)⟩, ⟨2,11,false,(227173/500000)⟩, ⟨3,12,true,(135813/1000000)⟩, ⟨4,10,true,(353261/500000)⟩, ⟨5,5,false,(437197/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123597/1000000),(46253/100000)), ((61889/500000),(58193/125000)), ((106891/200000),(876221/1000000)), ((272069/500000),(874887/1000000)), ((133177/250000),(876221/1000000)), ((565747/1000000),(437197/500000)), ((30967/250000),(95227/250000)), ((88407/250000),(644647/1000000)), ((240423/500000),(783221/1000000)), ((250387/1000000),(552301/1000000)), ((353261/500000),1), ((123597/1000000),(227173/500000)), ((135813/1000000),(476439/1000000)), ((739193/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(739193/1000000)⟩, ⟨6,6,true,(30967/250000)⟩, ⟨7,7,false,(644647/1000000)⟩, ⟨8,9,true,(113411/500000)⟩, ⟨9,9,true,(250387/1000000)⟩, ⟨10,0,false,(46253/100000)⟩, ⟨10,7,true,(88407/250000)⟩, ⟨11,8,true,(240423/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123597/1000000),(46253/100000)), ((12387/100000),(58193/125000)), ((106891/200000),(219033/250000)), ((272069/500000),(874379/1000000)), ((133177/250000),(219033/250000)), ((565837/1000000),(874379/1000000)), ((30967/250000),(23723/62500)), ((88407/250000),(644647/1000000)), ((240423/500000),(783221/1000000)), ((250387/1000000),(552301/1000000)), ((353261/500000),1), ((123597/1000000),(227173/500000)), ((135813/1000000),(476439/1000000)), ((739193/1000000),1)]
def cutGroup2 : List Cut := [⟨12,6,false,(23723/62500)⟩, ⟨13,3,false,(437197/500000)⟩, ⟨14,2,false,(219033/250000)⟩, ⟨15,4,false,(219033/250000)⟩, ⟨16,3,false,(874379/1000000)⟩, ⟨17,5,false,(874379/1000000)⟩, ⟨18,1,true,(12387/100000)⟩, ⟨19,5,true,(565837/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123627/1000000),(46253/100000)), ((12387/100000),(465217/1000000)), ((272069/500000),(219033/250000)), ((136053/250000),(874379/1000000)), ((272069/500000),(219033/250000)), ((565837/1000000),(874379/1000000)), ((30967/250000),(23723/62500)), ((88407/250000),(644647/1000000)), ((240423/500000),(783221/1000000)), ((250387/1000000),(552301/1000000)), ((353261/500000),1), ((123627/1000000),(226897/500000)), ((135813/1000000),(47633/100000)), ((739193/1000000),1)]
def cutGroup3 : List Cut := [⟨20,4,true,(272069/500000)⟩, ⟨21,2,true,(272069/500000)⟩, ⟨22,0,true,(123627/1000000)⟩, ⟨23,12,false,(47633/100000)⟩, ⟨24,11,true,(123627/1000000)⟩, ⟨1,1,false,(465217/1000000)⟩, ⟨2,3,true,(136053/250000)⟩, ⟨2,11,false,(226897/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123627/1000000),(92477/200000)), ((12387/100000),(465217/1000000)), ((272069/500000),(219033/250000)), ((136053/250000),(874379/1000000)), ((272069/500000),(219033/250000)), ((565837/1000000),(109291/125000)), ((30971/250000),(23723/62500)), ((88407/250000),(644551/1000000)), ((240423/500000),(783221/1000000)), ((250417/1000000),(552301/1000000)), ((89369/125000),1), ((123627/1000000),(226897/500000)), ((34029/250000),(47633/100000)), ((739437/1000000),1)]
def cutGroup4 : List Cut := [⟨3,12,true,(34029/250000)⟩, ⟨4,10,true,(89369/125000)⟩, ⟨5,5,false,(109291/125000)⟩, ⟨5,13,true,(739437/1000000)⟩, ⟨6,6,true,(30971/250000)⟩, ⟨7,7,false,(644551/1000000)⟩, ⟨9,9,true,(250417/1000000)⟩, ⟨10,0,false,(92477/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123627/1000000),(92477/200000)), ((12387/100000),(465217/1000000)), ((272069/500000),(219029/250000)), ((136053/250000),(109291/125000)), ((272069/500000),(219029/250000)), ((565837/1000000),(109291/125000)), ((30971/250000),(18969/50000)), ((353693/1000000),(644551/1000000)), ((481149/1000000),(195783/250000)), ((250417/1000000),(110377/200000)), ((89369/125000),1), ((123627/1000000),(226897/500000)), ((34029/250000),(47633/100000)), ((739437/1000000),1)]
def cutGroup5 : List Cut := [⟨10,7,true,(353693/1000000)⟩, ⟨11,8,true,(481149/1000000)⟩, ⟨11,9,false,(110377/200000)⟩, ⟨12,6,false,(18969/50000)⟩, ⟨25,8,false,(195783/250000)⟩, ⟨13,3,false,(109291/125000)⟩, ⟨14,2,false,(219029/250000)⟩, ⟨15,4,false,(219029/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123627/1000000),(92477/200000)), ((30971/250000),(465177/1000000)), ((136053/250000),(219029/250000)), ((136053/250000),(109291/125000)), ((136053/250000),(219029/250000)), ((282951/500000),(109291/125000)), ((30971/250000),(18969/50000)), ((353693/1000000),(644551/1000000)), ((481149/1000000),(195783/250000)), ((250417/1000000),(110377/200000)), ((89369/125000),1), ((123627/1000000),(56717/125000)), ((27237/200000),(238157/500000)), ((739437/1000000),1)]
def cutGroup6 : List Cut := [⟨18,1,true,(30971/250000)⟩, ⟨19,5,true,(282951/500000)⟩, ⟨20,4,true,(136053/250000)⟩, ⟨21,2,true,(136053/250000)⟩, ⟨23,12,false,(238157/500000)⟩, ⟨1,1,false,(465177/1000000)⟩, ⟨2,11,false,(56717/125000)⟩, ⟨3,12,true,(27237/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123627/1000000),(462361/1000000)), ((30971/250000),(465177/1000000)), ((136053/250000),(219029/250000)), ((136053/250000),(109291/125000)), ((136053/250000),(219029/250000)), ((282951/500000),(874313/1000000)), ((30971/250000),(94839/250000)), ((353693/1000000),(322267/500000)), ((24059/50000),(195783/250000)), ((250417/1000000),(551753/1000000)), ((357513/500000),1), ((123627/1000000),(56717/125000)), ((27237/200000),(238157/500000)), ((739529/1000000),1)]
def cutGroup7 : List Cut := [⟨4,10,true,(357513/500000)⟩, ⟨5,5,false,(874313/1000000)⟩, ⟨5,13,true,(739529/1000000)⟩, ⟨7,7,false,(322267/500000)⟩, ⟨10,0,false,(462361/1000000)⟩, ⟨11,8,true,(24059/50000)⟩, ⟨11,9,false,(551753/1000000)⟩, ⟨12,6,false,(94839/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨25,8,false,(195779/250000)⟩, ⟨13,3,false,(874313/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  exact coordinate_bounds p hbox hs hstate39


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9197834119/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-11651280381/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-2837157411/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-21628401413/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-25108871703/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-46582972007/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-2844904713/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-20607/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-44912529/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-35847103313/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-37693366827/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨158, false, (8215822039/10000000000)⟩, ⟨148, false, (375343/500000)⟩, ⟨359, false, (739931/1000000)⟩, ⟨135, false, (219029/250000)⟩, ⟨349, false, (812531310451/1000000000000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨129, false, (474914223881/1000000000000)⟩, ⟨127, false, (161182119067/250000000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨248, false, (82211001947/125000000000)⟩, ⟨124, false, (874313/1000000)⟩, ⟨123, false, (82210777077/125000000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨234, false, (82210777077/125000000000)⟩, ⟨79, false, (334517411059/500000000000)⟩, ⟨17, false, (73484277197/125000000000)⟩, ⟨59, false, (648455550263/1000000000000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨35, false, (219029/250000)⟩, ⟨34, false, (803983143/976562500)⟩, ⟨29, false, (470326314457/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (54144832807/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨349, true, (15459642833/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (13672476099/25000000000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (22609278491/62500000000)⟩, ⟨249, true, (169889529387/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨245, true, (175533690093/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (172579357/976562500)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8786537607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (8215822039/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((8215822039/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (375343/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((375343/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (739931/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((739931/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (219029/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((219029/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (812531310451/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((812531310451/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (874313/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((874313/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (474914223881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((474914223881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (161182119067/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((161182119067/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (824466309907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((824466309907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (82211001947/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((82211001947/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (874313/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((874313/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (82210777077/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((82210777077/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (94029/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((94029/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (82210777077/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((82210777077/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,9) true (334517411059/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((334517411059/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (73484277197/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((73484277197/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (648455550263/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((648455550263/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (82211001947/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((82211001947/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (413344839073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((413344839073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (82211001947/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((82211001947/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (219029/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((219029/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (803983143/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((803983143/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (470326314457/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((470326314457/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (54144832807/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-54144832807/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (125687/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-125687/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (136053/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-136053/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (15459642833/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-15459642833/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13672476099/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13672476099/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (30971/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30971/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (22609278491/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-22609278491/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (169889529387/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-169889529387/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (55581231087/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-55581231087/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (175533690093/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-175533690093/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (172579357/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-172579357/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (136053/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-136053/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (8786537607/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-8786537607/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 3 5 1 7 8
def clause : Clause := [[(-1,[157, 38]), (-1,[178, 35]), (-1,[578, 13]), (1,[158, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,2,3,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (120409/62500)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (-1,[56, 123]), (1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (-1,[239, 56]), (1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (139/250) (38/125) (120409/62500) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (139/250) (15459642833/50000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (15459642833/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-15459642833/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 62, 69, 68, 18], ⟨25, true, (215053/1000000)⟩⟩, ⟨.polynomial 1, [56, 41, 54, 43, 14], ⟨138, true, (58393/500000)⟩⟩, ⟨.polynomial 2, [53, 37, 49, 44, 13], ⟨146, true, (19491/125000)⟩⟩, ⟨.polynomial 3, [51, 38, 50, 41, 14], ⟨156, true, (128107/1000000)⟩⟩, ⟨.polynomial 4, [59, 30, 49, 42, 12], ⟨139, true, (215633/1000000)⟩⟩, ⟨.polynomial 5, [56, 31, 50, 37, 13], ⟨149, true, (26307/250000)⟩⟩, ⟨.polynomial 6, [33, 72, 29, 74, 31, 73, 6], ⟨37, true, (1177/10000)⟩⟩, ⟨.polynomial 7, [62, 70, 42, 6, 54, 75, 24], ⟨236, true, (29363/200000)⟩⟩]
def state0 : List Endpoint := [⟨236, true, (29363/200000)⟩, ⟨37, true, (1177/10000)⟩, ⟨149, true, (26307/250000)⟩, ⟨139, true, (215633/1000000)⟩, ⟨156, true, (128107/1000000)⟩, ⟨146, true, (19491/125000)⟩, ⟨138, true, (58393/500000)⟩, ⟨25, true, (215053/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [43, 70, 32, 76, 3, 71, 25], ⟨369, true, (146897/1000000)⟩⟩, ⟨.polynomial 9, [65, 70, 47, 80, 64, 72, 17], ⟨36, true, (124329/1000000)⟩⟩, ⟨.polynomial 10, [62, 71, 42, 81, 61, 73, 18], ⟨46, true, (96673/1000000)⟩⟩, ⟨.polynomial 11, [79, 61, 48, 84, 4, 63, 24], ⟨57, true, (133217/1000000)⟩⟩, ⟨.polynomial 12, [49, 61, 45, 64, 48, 62, 25], ⟨579, true, (112319/1000000)⟩⟩, ⟨.polynomial 13, [36, 70, 47, 64, 11, 63, 22], ⟨137, true, (841/6250)⟩⟩, ⟨.polynomial 14, [87, 51, 64, 82, 84, 57, 26], ⟨47, true, (26081/250000)⟩⟩, ⟨.polynomial 15, [0, 51, 73, 58, 79, 52, 35], ⟨479, true, (102289/1000000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (102289/1000000)⟩, ⟨47, true, (26081/250000)⟩, ⟨137, true, (841/6250)⟩, ⟨579, true, (112319/1000000)⟩, ⟨57, true, (133217/1000000)⟩, ⟨46, true, (96673/1000000)⟩, ⟨36, true, (124329/1000000)⟩, ⟨369, true, (146897/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 53, 62, 59, 66, 54, 28], ⟨147, true, (90973/500000)⟩⟩, ⟨.polynomial 17, [16, 52, 80, 72, 88, 55, 36], ⟨256, true, (29363/200000)⟩⟩, ⟨.polynomial 18, [81, 13, 77, 56, 80, 53, 37], ⟨569, true, (146897/1000000)⟩⟩, ⟨.polynomial 19, [71, 5, 50, 74, 69, 57, 24], ⟨257, true, (114579/1000000)⟩⟩, ⟨.polynomial 20, [94, 51, 88, 70, 19, 61, 32], ⟨47, true, (105367/1000000)⟩⟩, ⟨.polynomial 21, [11, 82, 56], ⟨13, true, (310329/1000000)⟩⟩, ⟨.polynomial 22, [12, 81, 13], ⟨39, true, (182113/500000)⟩⟩, ⟨.polynomial 23, [86, 84, 19], ⟨15, true, (314107/1000000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (314107/1000000)⟩, ⟨39, true, (182113/500000)⟩, ⟨13, true, (310329/1000000)⟩, ⟨47, true, (105367/1000000)⟩, ⟨257, true, (114579/1000000)⟩, ⟨569, true, (146897/1000000)⟩, ⟨256, true, (29363/200000)⟩, ⟨147, true, (90973/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [87, 83, 5], ⟨59, true, (332897/1000000)⟩⟩, ⟨.polynomial 25, [79, 5, 62], ⟨235, true, (300579/1000000)⟩⟩, ⟨.polynomial 26, [18, 73, 61], ⟨123, true, (66563/200000)⟩⟩, ⟨.polynomial 27, [9, 74, 23], ⟨125, true, (183961/500000)⟩⟩, ⟨.polynomial 28, [65, 61, 15], ⟨359, true, (298319/1000000)⟩⟩, ⟨.polynomial 29, [12, 57, 52], ⟨148, true, (183973/500000)⟩⟩, ⟨.polynomial 30, [99, 44], ⟨27, true, (19307/200000)⟩⟩, ⟨.polynomial 31, [9, 46], ⟨37, true, (32999/250000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (32999/250000)⟩, ⟨27, true, (19307/200000)⟩, ⟨148, true, (183973/500000)⟩, ⟨359, true, (298319/1000000)⟩, ⟨125, true, (183961/500000)⟩, ⟨123, true, (66563/200000)⟩, ⟨235, true, (300579/1000000)⟩, ⟨59, true, (332897/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 39], ⟨237, true, (123063/1000000)⟩⟩, ⟨.polynomial 33, [9], ⟨13, true, (314107/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 78, 93, 105, 102, 8, 5], ⟨356, true, (347387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [56, 76, 14, 3, 10, 6, 64], ⟨579, true, (146377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 73, 24, 4, 96, 31, 62], ⟨179, true, (55823/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 72, 98, 27, 102, 80, 69], ⟨456, true, (8231/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [57, 73, 99, 28, 13, 9, 64], ⟨569, true, (31191/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 74, 100, 29, 97, 72, 2], ⟨679, true, (61413/500000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (61413/500000)⟩, ⟨569, true, (31191/200000)⟩, ⟨456, true, (8231/62500)⟩, ⟨179, true, (55823/500000)⟩, ⟨579, true, (146377/1000000)⟩, ⟨356, true, (347387/1000000)⟩, ⟨13, true, (314107/1000000)⟩, ⟨237, true, (123063/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨679, true, (61413/500000)⟩, ⟨569, true, (31191/200000)⟩, ⟨456, true, (8231/62500)⟩, ⟨579, true, (146377/1000000)⟩, ⟨356, true, (347387/1000000)⟩, ⟨13, true, (314107/1000000)⟩, ⟨237, true, (123063/1000000)⟩, ⟨27, true, (19307/200000)⟩, ⟨148, true, (183973/500000)⟩, ⟨125, true, (183961/500000)⟩, ⟨123, true, (66563/200000)⟩, ⟨235, true, (300579/1000000)⟩, ⟨39, true, (182113/500000)⟩, ⟨257, true, (114579/1000000)⟩, ⟨256, true, (29363/200000)⟩, ⟨147, true, (90973/500000)⟩, ⟨479, true, (102289/1000000)⟩, ⟨137, true, (841/6250)⟩, ⟨46, true, (96673/1000000)⟩, ⟨149, true, (26307/250000)⟩, ⟨156, true, (128107/1000000)⟩, ⟨146, true, (19491/125000)⟩, ⟨138, true, (58393/500000)⟩, ⟨25, true, (215053/1000000)⟩, ⟨158, false, (8215822039/10000000000)⟩, ⟨148, false, (375343/500000)⟩, ⟨359, false, (739931/1000000)⟩, ⟨135, false, (219029/250000)⟩, ⟨349, false, (812531310451/1000000000000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨129, false, (474914223881/1000000000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨248, false, (82211001947/125000000000)⟩, ⟨124, false, (874313/1000000)⟩, ⟨123, false, (82210777077/125000000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨234, false, (82210777077/125000000000)⟩, ⟨59, false, (648455550263/1000000000000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨35, false, (219029/250000)⟩, ⟨34, false, (803983143/976562500)⟩, ⟨29, false, (470326314457/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨349, true, (15459642833/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (13672476099/25000000000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (169889529387/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨245, true, (175533690093/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (172579357/976562500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8786537607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 17, 20, 22, 23, 24, 26, 29, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 97, 99, 100, 101, 103, 105, 106, 108, 109, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [38, 20, 73, 74, 82, 11, 10], ⟨236, true, (156263/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [39, 21, 74, 75, 82, 69, 68], ⟨246, true, (45869/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [40, 22, 75, 76, 9, 15, 65], ⟨267, true, (124887/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [40, 4, 74, 77, 80, 15], ⟨36, true, (65143/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [40, 62, 70, 10, 83, 0, 22], ⟨67, true, (98959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [41, 63, 71, 11, 14, 60, 55], ⟨157, true, (219121/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [42, 64, 72, 12, 20, 10, 8], ⟨567, true, (164333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [41, 60, 71, 6, 72, 63, 26], ⟨469, true, (41809/250000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (41809/250000)⟩, ⟨567, true, (164333/1000000)⟩, ⟨157, true, (219121/1000000)⟩, ⟨67, true, (98959/1000000)⟩, ⟨36, true, (65143/500000)⟩, ⟨267, true, (124887/1000000)⟩, ⟨246, true, (45869/200000)⟩, ⟨236, true, (156263/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 29, 72, 6, 77, 65, 30], ⟨368, true, (99239/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [39, 54, 70, 73, 79, 68, 65], ⟨346, true, (337373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 26, 61, 68, 63, 31, 55], ⟨167, true, (50101/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [38, 5, 28, 65, 68, 60, 19], ⟨478, true, (24437/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [38, 15, 63, 66, 94, 35, 90], ⟨27, true, (65859/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [38, 57, 1, 28, 83, 23, 82], ⟨237, true, (38769/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [39, 58, 2, 29, 4, 67, 5], ⟨367, true, (62393/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 59, 61, 9, 92, 20, 91], ⟨37, true, (169103/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (169103/1000000)⟩, ⟨367, true, (62393/500000)⟩, ⟨237, true, (38769/250000)⟩, ⟨27, true, (65859/500000)⟩, ⟨478, true, (24437/200000)⟩, ⟨167, true, (50101/500000)⟩, ⟨346, true, (337373/1000000)⟩, ⟨368, true, (99239/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [26, 46], ⟨239, true, (62693/250000)⟩⟩, ⟨.polynomial 35, [35, 88, 9], ⟨49, true, (356909/1000000)⟩⟩, ⟨.polynomial 36, [92, 89, 19], ⟨59, true, (68391/200000)⟩⟩, ⟨.polynomial 37, [14, 90, 19], ⟨79, true, (62957/200000)⟩⟩, ⟨.polynomial 38, [6, 86, 78], ⟨234, true, (85269/250000)⟩⟩, ⟨.polynomial 39, [20, 85, 74], ⟨123, true, (342263/1000000)⟩⟩, ⟨.polynomial 40, [86, 19, 11], ⟨127, true, (318089/1000000)⟩⟩, ⟨.polynomial 41, [77, 8, 16], ⟨356, true, (382119/1000000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (382119/1000000)⟩, ⟨127, true, (318089/1000000)⟩, ⟨123, true, (342263/1000000)⟩, ⟨234, true, (85269/250000)⟩, ⟨79, true, (62957/200000)⟩, ⟨59, true, (68391/200000)⟩, ⟨49, true, (356909/1000000)⟩, ⟨239, true, (62693/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨356, true, (382119/1000000)⟩, ⟨127, true, (318089/1000000)⟩, ⟨123, true, (342263/1000000)⟩, ⟨234, true, (85269/250000)⟩, ⟨79, true, (62957/200000)⟩, ⟨59, true, (68391/200000)⟩, ⟨49, true, (356909/1000000)⟩, ⟨239, true, (62693/250000)⟩, ⟨37, true, (169103/1000000)⟩, ⟨237, true, (38769/250000)⟩, ⟨27, true, (65859/500000)⟩, ⟨478, true, (24437/200000)⟩, ⟨167, true, (50101/500000)⟩, ⟨579, true, (146377/1000000)⟩, ⟨146, true, (19491/125000)⟩, ⟨158, false, (8215822039/10000000000)⟩, ⟨148, false, (375343/500000)⟩, ⟨359, false, (739931/1000000)⟩, ⟨135, false, (219029/250000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨129, false, (474914223881/1000000000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨248, false, (82211001947/125000000000)⟩, ⟨124, false, (874313/1000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨234, false, (82210777077/125000000000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨35, false, (219029/250000)⟩, ⟨34, false, (803983143/976562500)⟩, ⟨29, false, (470326314457/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (13672476099/25000000000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨245, true, (175533690093/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (172579357/976562500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8786537607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 27, 45, 48, 49, 50, 51, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [42, 39, 13], ⟨359, true, (332377/1000000)⟩⟩, ⟨.polynomial 0, [67, 6, 63, 62, 28], ⟨25, true, (44427/200000)⟩⟩, ⟨.polynomial 1, [4, 46, 56, 48, 27], ⟨138, true, (125731/1000000)⟩⟩, ⟨.polynomial 4, [5, 38, 52, 46, 24], ⟨139, true, (222769/1000000)⟩⟩, ⟨.polynomial 7, [6, 62, 45, 2, 54, 65, 30], ⟨236, true, (78381/500000)⟩⟩, ⟨.polynomial 43, [48, 60, 46, 10, 5, 61, 32], ⟨156, true, (71339/500000)⟩⟩, ⟨.polynomial 13, [38, 9, 46, 58, 3, 57, 28], ⟨137, true, (72301/500000)⟩⟩, ⟨.polynomial 44, [68, 57, 7, 71, 65, 9, 28], ⟨36, true, (143097/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (143097/1000000)⟩, ⟨137, true, (72301/500000)⟩, ⟨156, true, (71339/500000)⟩, ⟨236, true, (78381/500000)⟩, ⟨139, true, (222769/1000000)⟩, ⟨138, true, (125731/1000000)⟩, ⟨25, true, (44427/200000)⟩, ⟨359, true, (332377/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [55, 9, 46, 17, 51, 59, 27], ⟨257, true, (125251/1000000)⟩⟩, ⟨.polynomial 14, [74, 51, 60, 70, 19, 56, 33], ⟨47, true, (1107/10000)⟩⟩, ⟨.polynomial 15, [0, 9, 14, 57, 16, 52, 39], ⟨479, true, (124393/1000000)⟩⟩, ⟨.polynomial 16, [63, 53, 12, 58, 62, 54, 35], ⟨147, true, (188383/1000000)⟩⟩, ⟨.polynomial 18, [70, 8, 67, 55, 17, 53, 40], ⟨569, true, (19601/125000)⟩⟩, ⟨.polynomial 46, [79, 0, 20, 71, 75, 13, 40], ⟨256, true, (174813/1000000)⟩⟩, ⟨.polynomial 21, [6, 71, 55], ⟨13, true, (329097/1000000)⟩⟩, ⟨.polynomial 24, [73, 70, 2], ⟨59, true, (42851/125000)⟩⟩]
def state9 : List Endpoint := [⟨59, true, (42851/125000)⟩, ⟨13, true, (329097/1000000)⟩, ⟨256, true, (174813/1000000)⟩, ⟨569, true, (19601/125000)⟩, ⟨147, true, (188383/1000000)⟩, ⟨479, true, (124393/1000000)⟩, ⟨47, true, (1107/10000)⟩, ⟨257, true, (125251/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [25, 7, 58], ⟨235, true, (373327/1000000)⟩⟩, ⟨.polynomial 26, [12, 67, 58], ⟨123, true, (171381/500000)⟩⟩, ⟨.polynomial 27, [4, 68, 12], ⟨125, true, (410491/1000000)⟩⟩, ⟨.polynomial 47, [64, 58, 8], ⟨349, true, (310393/1000000)⟩⟩, ⟨.polynomial 29, [8, 31, 52], ⟨148, true, (25223/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [52, 69, 76, 84, 82, 4, 20], ⟨356, true, (382361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [52, 67, 12, 30, 6, 21, 58], ⟨579, true, (76703/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 64, 80, 15, 82, 70, 61], ⟨456, true, (131747/1000000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (131747/1000000)⟩, ⟨579, true, (76703/500000)⟩, ⟨356, true, (382361/1000000)⟩, ⟨148, true, (25223/62500)⟩, ⟨349, true, (310393/1000000)⟩, ⟨125, true, (410491/1000000)⟩, ⟨123, true, (171381/500000)⟩, ⟨235, true, (373327/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [52, 65, 81, 16, 8, 23, 59], ⟨569, true, (40543/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [51, 19, 82, 83, 91, 8, 7], ⟨236, true, (41989/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [52, 20, 83, 84, 91, 79, 78], ⟨246, true, (229349/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [53, 21, 84, 85, 37, 18, 28], ⟨267, true, (76961/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [53, 73, 79, 37, 9, 71, 66], ⟨157, true, (225141/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [54, 74, 80, 38, 15, 7, 5], ⟨567, true, (86637/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 44, 80, 3, 84, 74, 27], ⟨368, true, (20317/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [51, 64, 79, 81, 34, 77, 11], ⟨346, true, (72543/200000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (72543/200000)⟩, ⟨368, true, (20317/200000)⟩, ⟨567, true, (86637/500000)⟩, ⟨157, true, (225141/1000000)⟩, ⟨267, true, (76961/500000)⟩, ⟨246, true, (229349/1000000)⟩, ⟨236, true, (41989/250000)⟩, ⟨569, true, (40543/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨346, true, (72543/200000)⟩, ⟨368, true, (20317/200000)⟩, ⟨567, true, (86637/500000)⟩, ⟨157, true, (225141/1000000)⟩, ⟨267, true, (76961/500000)⟩, ⟨236, true, (41989/250000)⟩, ⟨569, true, (40543/250000)⟩, ⟨579, true, (76703/500000)⟩, ⟨148, true, (25223/62500)⟩, ⟨123, true, (171381/500000)⟩, ⟨13, true, (329097/1000000)⟩, ⟨147, true, (188383/1000000)⟩, ⟨137, true, (72301/500000)⟩, ⟨25, true, (44427/200000)⟩, ⟨234, true, (85269/250000)⟩, ⟨167, true, (50101/500000)⟩, ⟨146, true, (19491/125000)⟩, ⟨158, false, (8215822039/10000000000)⟩, ⟨148, false, (375343/500000)⟩, ⟨359, false, (739931/1000000)⟩, ⟨135, false, (219029/250000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨129, false, (474914223881/1000000000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨248, false, (82211001947/125000000000)⟩, ⟨124, false, (874313/1000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨234, false, (82210777077/125000000000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨34, false, (803983143/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (13672476099/25000000000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨245, true, (175533690093/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (172579357/976562500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8786537607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 9, 11, 14, 17, 20, 25, 30, 35, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 3, 12, 41, 43, 36, 8], ⟨478, true, (62983/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [20, 8, 39, 42, 65, 14, 62], ⟨27, true, (2072/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [20, 34, 1, 13, 16, 11, 55], ⟨237, true, (165643/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [21, 35, 2, 14, 3, 43, 4], ⟨367, true, (16071/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [21, 36, 37, 7, 64, 14, 63], ⟨37, true, (427/2500)⟩⟩, ⟨.polynomial 34, [14, 27], ⟨239, true, (258267/1000000)⟩⟩, ⟨.polynomial 36, [63, 60, 12], ⟨59, true, (87043/250000)⟩⟩, ⟨.polynomial 38, [4, 57, 51], ⟨234, true, (351643/1000000)⟩⟩]
def state12 : List Endpoint := [⟨234, true, (351643/1000000)⟩, ⟨59, true, (87043/250000)⟩, ⟨239, true, (258267/1000000)⟩, ⟨37, true, (427/2500)⟩, ⟨367, true, (16071/125000)⟩, ⟨237, true, (165643/1000000)⟩, ⟨27, true, (2072/15625)⟩, ⟨478, true, (62983/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [13, 57, 48], ⟨123, true, (88489/250000)⟩⟩, ⟨.polynomial 40, [58, 13, 24], ⟨127, true, (86781/250000)⟩⟩, ⟨.polynomial 41, [51, 6, 12], ⟨356, true, (197421/500000)⟩⟩, ⟨.polynomial 42, [52, 49, 18], ⟨359, true, (169703/500000)⟩⟩, ⟨.polynomial 0, [76, 5, 73, 72, 41], ⟨25, true, (111417/500000)⟩⟩, ⟨.polynomial 1, [4, 56, 66, 58, 40], ⟨138, true, (25477/200000)⟩⟩, ⟨.polynomial 43, [56, 68, 54, 7, 3, 69, 43], ⟨156, true, (18101/125000)⟩⟩, ⟨.polynomial 13, [47, 7, 54, 66, 1, 65, 39], ⟨137, true, (146331/1000000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (146331/1000000)⟩, ⟨156, true, (18101/125000)⟩, ⟨138, true, (25477/200000)⟩, ⟨25, true, (111417/500000)⟩, ⟨359, true, (169703/500000)⟩, ⟨356, true, (197421/500000)⟩, ⟨127, true, (86781/250000)⟩, ⟨123, true, (88489/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 44, [76, 65, 5, 78, 73, 7, 39], ⟨36, true, (145851/1000000)⟩⟩, ⟨.polynomial 45, [63, 7, 54, 14, 59, 67, 38], ⟨257, true, (32721/250000)⟩⟩, ⟨.polynomial 14, [81, 59, 68, 78, 16, 64, 44], ⟨47, true, (110847/1000000)⟩⟩, ⟨.polynomial 16, [70, 60, 9, 65, 69, 61, 45], ⟨147, true, (38633/200000)⟩⟩, ⟨.polynomial 46, [84, 26, 14, 77, 81, 9, 49], ⟨256, true, (180553/1000000)⟩⟩, ⟨.polynomial 21, [4, 77, 61], ⟨13, true, (331851/1000000)⟩⟩, ⟨.polynomial 25, [19, 4, 63], ⟨235, true, (389527/1000000)⟩⟩, ⟨.polynomial 27, [2, 72, 8], ⟨125, true, (418361/1000000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (418361/1000000)⟩, ⟨235, true, (389527/1000000)⟩, ⟨13, true, (331851/1000000)⟩, ⟨256, true, (180553/1000000)⟩, ⟨147, true, (38633/200000)⟩, ⟨47, true, (110847/1000000)⟩, ⟨257, true, (32721/250000)⟩, ⟨36, true, (145851/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [4, 23, 56], ⟨148, true, (412131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [56, 69, 6, 20, 18, 13, 60], ⟨579, true, (155001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 66, 82, 9, 84, 72, 63], ⟨456, true, (26351/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [57, 67, 83, 10, 20, 15, 61], ⟨569, true, (6557/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [56, 13, 84, 85, 92, 5, 19], ⟨236, true, (17183/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 14, 85, 86, 92, 81, 80], ⟨246, true, (4587/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [58, 15, 86, 87, 28, 12, 20], ⟨267, true, (2023/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [58, 75, 81, 28, 7, 73, 68], ⟨157, true, (226253/1000000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (226253/1000000)⟩, ⟨267, true, (2023/12500)⟩, ⟨246, true, (4587/20000)⟩, ⟨236, true, (17183/100000)⟩, ⟨569, true, (6557/40000)⟩, ⟨456, true, (26351/200000)⟩, ⟨579, true, (155001/1000000)⟩, ⟨148, true, (412131/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [59, 76, 82, 29, 11, 21, 5], ⟨567, true, (175857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 49, 82, 3, 86, 76, 19], ⟨368, true, (102019/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 2, 18, 75, 77, 70, 9], ⟨478, true, (203/1600)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [54, 9, 73, 76, 99, 22, 96], ⟨27, true, (16587/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [54, 68, 1, 16, 28, 27, 89], ⟨237, true, (169147/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [54, 69, 70, 5, 97, 15, 96], ⟨37, true, (21389/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 70, 71, 6, 27, 78, 4], ⟨367, true, (129651/1000000)⟩⟩, ⟨.polynomial 34, [30, 61], ⟨239, true, (266701/1000000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (266701/1000000)⟩, ⟨367, true, (129651/1000000)⟩, ⟨37, true, (21389/125000)⟩, ⟨237, true, (169147/1000000)⟩, ⟨27, true, (16587/125000)⟩, ⟨478, true, (203/1600)⟩, ⟨368, true, (102019/1000000)⟩, ⟨567, true, (175857/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨239, true, (266701/1000000)⟩, ⟨367, true, (129651/1000000)⟩, ⟨37, true, (21389/125000)⟩, ⟨237, true, (169147/1000000)⟩, ⟨27, true, (16587/125000)⟩, ⟨478, true, (203/1600)⟩, ⟨567, true, (175857/1000000)⟩, ⟨267, true, (2023/12500)⟩, ⟨246, true, (4587/20000)⟩, ⟨236, true, (17183/100000)⟩, ⟨569, true, (6557/40000)⟩, ⟨579, true, (155001/1000000)⟩, ⟨167, true, (50101/500000)⟩, ⟨146, true, (19491/125000)⟩, ⟨158, false, (8215822039/10000000000)⟩, ⟨148, false, (375343/500000)⟩, ⟨359, false, (739931/1000000)⟩, ⟨135, false, (219029/250000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨129, false, (474914223881/1000000000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨248, false, (82211001947/125000000000)⟩, ⟨124, false, (874313/1000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨234, false, (82210777077/125000000000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨34, false, (803983143/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (13672476099/25000000000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (172579357/976562500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8786537607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [53, 50, 10], ⟨59, true, (13997/40000)⟩⟩, ⟨.polynomial 38, [4, 48, 42], ⟨234, true, (355147/1000000)⟩⟩, ⟨.polynomial 39, [11, 48, 39], ⟨123, true, (35783/100000)⟩⟩, ⟨.polynomial 40, [49, 10, 15], ⟨127, true, (177521/500000)⟩⟩, ⟨.polynomial 41, [42, 5, 10], ⟨356, true, (99627/250000)⟩⟩, ⟨.polynomial 42, [43, 40, 16], ⟨359, true, (341001/1000000)⟩⟩, ⟨.polynomial 0, [66, 5, 63, 62, 32], ⟨25, true, (223031/1000000)⟩⟩, ⟨.polynomial 1, [4, 47, 56, 49, 31], ⟨138, true, (127933/1000000)⟩⟩]
def state17 : List Endpoint := [⟨138, true, (127933/1000000)⟩, ⟨25, true, (223031/1000000)⟩, ⟨359, true, (341001/1000000)⟩, ⟨356, true, (99627/250000)⟩, ⟨127, true, (177521/500000)⟩, ⟨123, true, (35783/100000)⟩, ⟨234, true, (355147/1000000)⟩, ⟨59, true, (13997/40000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [47, 58, 45, 7, 3, 59, 34], ⟨156, true, (72709/500000)⟩⟩, ⟨.polynomial 13, [38, 7, 45, 57, 1, 56, 30], ⟨137, true, (146903/1000000)⟩⟩, ⟨.polynomial 44, [66, 56, 5, 68, 63, 7, 30], ⟨36, true, (73351/500000)⟩⟩, ⟨.polynomial 45, [54, 7, 45, 14, 50, 58, 29], ⟨257, true, (13251/100000)⟩⟩, ⟨.polynomial 14, [71, 50, 59, 68, 16, 55, 35], ⟨47, true, (110861/1000000)⟩⟩, ⟨.polynomial 16, [61, 51, 9, 56, 60, 52, 36], ⟨147, true, (194469/1000000)⟩⟩, ⟨.polynomial 46, [74, 24, 14, 67, 71, 9, 40], ⟨256, true, (22867/125000)⟩⟩, ⟨.polynomial 21, [4, 67, 52], ⟨13, true, (166351/500000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (166351/500000)⟩, ⟨256, true, (22867/125000)⟩, ⟨147, true, (194469/1000000)⟩, ⟨47, true, (110861/1000000)⟩, ⟨257, true, (13251/100000)⟩, ⟨36, true, (73351/500000)⟩, ⟨137, true, (146903/1000000)⟩, ⟨156, true, (72709/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [19, 4, 54], ⟨235, true, (394657/1000000)⟩⟩, ⟨.polynomial 27, [2, 63, 8], ⟨125, true, (210677/500000)⟩⟩, ⟨.polynomial 29, [4, 23, 47], ⟨148, true, (51793/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [47, 60, 6, 21, 18, 13, 51], ⟨579, true, (77709/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [47, 57, 72, 9, 74, 63, 54], ⟨456, true, (131757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 58, 73, 10, 20, 15, 52], ⟨569, true, (82199/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [47, 13, 74, 75, 82, 5, 19], ⟨236, true, (173103/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [48, 14, 75, 76, 27, 11, 19], ⟨267, true, (82009/500000)⟩⟩]
def state19 : List Endpoint := [⟨267, true, (82009/500000)⟩, ⟨236, true, (173103/1000000)⟩, ⟨569, true, (82199/500000)⟩, ⟨456, true, (131757/1000000)⟩, ⟨579, true, (77709/500000)⟩, ⟨148, true, (51793/125000)⟩, ⟨125, true, (210677/500000)⟩, ⟨235, true, (394657/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [48, 65, 71, 27, 6, 63, 58], ⟨157, true, (226677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 66, 72, 28, 10, 20, 4], ⟨567, true, (176713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 39, 72, 34, 75, 66, 18], ⟨368, true, (102163/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 2, 17, 65, 67, 60, 8], ⟨478, true, (12711/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [44, 8, 63, 66, 88, 21, 85], ⟨27, true, (132721/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [44, 58, 1, 15, 27, 26, 78], ⟨237, true, (85159/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [44, 59, 60, 5, 86, 14, 85], ⟨37, true, (21401/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 60, 61, 6, 26, 68, 4], ⟨367, true, (13011/100000)⟩⟩]
def state20 : List Endpoint := [⟨367, true, (13011/100000)⟩, ⟨37, true, (21401/125000)⟩, ⟨237, true, (85159/500000)⟩, ⟨27, true, (132721/1000000)⟩, ⟨478, true, (12711/100000)⟩, ⟨368, true, (102163/1000000)⟩, ⟨567, true, (176713/1000000)⟩, ⟨157, true, (226677/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨367, true, (13011/100000)⟩, ⟨37, true, (21401/125000)⟩, ⟨237, true, (85159/500000)⟩, ⟨27, true, (132721/1000000)⟩, ⟨478, true, (12711/100000)⟩, ⟨567, true, (176713/1000000)⟩, ⟨267, true, (82009/500000)⟩, ⟨236, true, (173103/1000000)⟩, ⟨569, true, (82199/500000)⟩, ⟨579, true, (77709/500000)⟩, ⟨123, true, (35783/100000)⟩, ⟨246, true, (4587/20000)⟩, ⟨167, true, (50101/500000)⟩, ⟨146, true, (19491/125000)⟩, ⟨158, false, (8215822039/10000000000)⟩, ⟨148, false, (375343/500000)⟩, ⟨359, false, (739931/1000000)⟩, ⟨135, false, (219029/250000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨129, false, (474914223881/1000000000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨248, false, (82211001947/125000000000)⟩, ⟨124, false, (874313/1000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨234, false, (82210777077/125000000000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨34, false, (803983143/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (13672476099/25000000000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (172579357/976562500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8786537607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 29, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [10, 19], ⟨239, true, (13481/50000)⟩⟩, ⟨.polynomial 36, [54, 51, 9], ⟨59, true, (175199/500000)⟩⟩, ⟨.polynomial 38, [4, 49, 43], ⟨234, true, (178159/500000)⟩⟩, ⟨.polynomial 39, [10, 49, 40], ⟨123, true, (359103/1000000)⟩⟩, ⟨.polynomial 40, [50, 10, 16], ⟨127, true, (17861/50000)⟩⟩, ⟨.polynomial 41, [43, 5, 10], ⟨356, true, (399823/1000000)⟩⟩, ⟨.polynomial 42, [44, 41, 15], ⟨359, true, (170709/500000)⟩⟩, ⟨.polynomial 0, [67, 5, 64, 63, 33], ⟨25, true, (44617/200000)⟩⟩]
def state21 : List Endpoint := [⟨25, true, (44617/200000)⟩, ⟨359, true, (170709/500000)⟩, ⟨356, true, (399823/1000000)⟩, ⟨127, true, (17861/50000)⟩, ⟨123, true, (359103/1000000)⟩, ⟨234, true, (178159/500000)⟩, ⟨59, true, (175199/500000)⟩, ⟨239, true, (13481/50000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 1, [4, 48, 57, 50, 32], ⟨138, true, (128113/1000000)⟩⟩, ⟨.polynomial 43, [48, 59, 46, 7, 3, 60, 35], ⟨156, true, (145619/1000000)⟩⟩, ⟨.polynomial 13, [39, 7, 46, 58, 1, 57, 31], ⟨137, true, (29419/200000)⟩⟩, ⟨.polynomial 44, [67, 57, 5, 69, 64, 7, 31], ⟨36, true, (73497/500000)⟩⟩, ⟨.polynomial 45, [55, 7, 46, 14, 51, 59, 30], ⟨257, true, (132987/1000000)⟩⟩, ⟨.polynomial 14, [72, 51, 60, 69, 16, 56, 36], ⟨47, true, (22173/200000)⟩⟩, ⟨.polynomial 16, [62, 52, 9, 57, 61, 53, 37], ⟨147, true, (48707/250000)⟩⟩, ⟨.polynomial 46, [75, 23, 14, 68, 72, 9, 41], ⟨256, true, (91881/500000)⟩⟩]
def state22 : List Endpoint := [⟨256, true, (91881/500000)⟩, ⟨147, true, (48707/250000)⟩, ⟨47, true, (22173/200000)⟩, ⟨257, true, (132987/1000000)⟩, ⟨36, true, (73497/500000)⟩, ⟨137, true, (29419/200000)⟩, ⟨156, true, (145619/1000000)⟩, ⟨138, true, (128113/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [4, 68, 53], ⟨13, true, (166497/500000)⟩⟩, ⟨.polynomial 25, [19, 4, 55], ⟨235, true, (79261/200000)⟩⟩, ⟨.polynomial 27, [2, 64, 8], ⟨125, true, (422381/1000000)⟩⟩, ⟨.polynomial 29, [4, 23, 48], ⟨148, true, (207469/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [48, 61, 6, 21, 18, 13, 52], ⟨579, true, (155529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 58, 73, 9, 75, 64, 55], ⟨456, true, (65879/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [49, 59, 74, 10, 20, 15, 53], ⟨569, true, (41131/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 13, 75, 76, 83, 5, 19], ⟨236, true, (43379/250000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (43379/250000)⟩, ⟨569, true, (41131/250000)⟩, ⟨456, true, (65879/500000)⟩, ⟨579, true, (155529/1000000)⟩, ⟨148, true, (207469/500000)⟩, ⟨125, true, (422381/1000000)⟩, ⟨235, true, (79261/200000)⟩, ⟨13, true, (166497/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [49, 14, 76, 77, 27, 11, 19], ⟨267, true, (164503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [49, 66, 72, 27, 6, 64, 59], ⟨157, true, (113411/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [50, 67, 73, 28, 10, 20, 4], ⟨567, true, (177017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 40, 73, 38, 76, 67, 18], ⟨368, true, (10221/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 2, 17, 66, 68, 61, 8], ⟨478, true, (127173/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [45, 8, 64, 67, 89, 21, 86], ⟨27, true, (132727/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [45, 59, 1, 15, 27, 26, 79], ⟨237, true, (170701/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [45, 60, 61, 5, 87, 14, 86], ⟨37, true, (171241/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (171241/1000000)⟩, ⟨237, true, (170701/1000000)⟩, ⟨27, true, (132727/1000000)⟩, ⟨478, true, (127173/1000000)⟩, ⟨368, true, (10221/100000)⟩, ⟨567, true, (177017/1000000)⟩, ⟨157, true, (113411/500000)⟩, ⟨267, true, (164503/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 61, 62, 6, 26, 69, 4], ⟨367, true, (130273/1000000)⟩⟩, ⟨.polynomial 34, [29, 52], ⟨239, true, (13529/50000)⟩⟩, ⟨.polynomial 36, [87, 84, 11], ⟨59, true, (87631/250000)⟩⟩, ⟨.polynomial 38, [4, 82, 76], ⟨234, true, (356701/1000000)⟩⟩, ⟨.polynomial 39, [12, 82, 73], ⟨123, true, (89879/250000)⟩⟩, ⟨.polynomial 40, [83, 12, 49], ⟨127, true, (71541/200000)⟩⟩, ⟨.polynomial 41, [76, 5, 11], ⟨356, true, (40029/100000)⟩⟩, ⟨.polynomial 42, [77, 74, 18], ⟨359, true, (341529/1000000)⟩⟩]
def state25 : List Endpoint := [⟨359, true, (341529/1000000)⟩, ⟨356, true, (40029/100000)⟩, ⟨127, true, (71541/200000)⟩, ⟨123, true, (89879/250000)⟩, ⟨234, true, (356701/1000000)⟩, ⟨59, true, (87631/250000)⟩, ⟨239, true, (13529/50000)⟩, ⟨367, true, (130273/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨359, true, (341529/1000000)⟩, ⟨356, true, (40029/100000)⟩, ⟨127, true, (71541/200000)⟩, ⟨123, true, (89879/250000)⟩, ⟨234, true, (356701/1000000)⟩, ⟨59, true, (87631/250000)⟩, ⟨239, true, (13529/50000)⟩, ⟨37, true, (171241/1000000)⟩, ⟨237, true, (170701/1000000)⟩, ⟨27, true, (132727/1000000)⟩, ⟨478, true, (127173/1000000)⟩, ⟨569, true, (41131/250000)⟩, ⟨456, true, (65879/500000)⟩, ⟨246, true, (4587/20000)⟩, ⟨167, true, (50101/500000)⟩, ⟨146, true, (19491/125000)⟩, ⟨158, false, (8215822039/10000000000)⟩, ⟨148, false, (375343/500000)⟩, ⟨359, false, (739931/1000000)⟩, ⟨135, false, (219029/250000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨129, false, (474914223881/1000000000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨248, false, (82211001947/125000000000)⟩, ⟨124, false, (874313/1000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨234, false, (82210777077/125000000000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨34, false, (803983143/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (13672476099/25000000000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8786537607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 17, 18, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [61, 5, 58, 57, 28], ⟨25, true, (223099/1000000)⟩⟩, ⟨.polynomial 1, [4, 43, 52, 45, 27], ⟨138, true, (128171/1000000)⟩⟩, ⟨.polynomial 43, [43, 54, 41, 7, 3, 55, 30], ⟨156, true, (72843/500000)⟩⟩, ⟨.polynomial 13, [34, 7, 41, 53, 1, 52, 26], ⟨137, true, (147157/1000000)⟩⟩, ⟨.polynomial 44, [61, 52, 5, 63, 59, 7, 26], ⟨36, true, (147093/1000000)⟩⟩, ⟨.polynomial 45, [50, 7, 41, 13, 46, 54, 25], ⟨257, true, (13311/100000)⟩⟩, ⟨.polynomial 14, [66, 46, 55, 63, 15, 51, 31], ⟨47, true, (55433/500000)⟩⟩, ⟨.polynomial 16, [57, 47, 9, 52, 56, 48, 32], ⟨147, true, (48727/250000)⟩⟩]
def state26 : List Endpoint := [⟨147, true, (48727/250000)⟩, ⟨47, true, (55433/500000)⟩, ⟨257, true, (13311/100000)⟩, ⟨36, true, (147093/1000000)⟩, ⟨137, true, (147157/1000000)⟩, ⟨156, true, (72843/500000)⟩, ⟨138, true, (128171/1000000)⟩, ⟨25, true, (223099/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 46, [69, 19, 14, 63, 66, 9, 36], ⟨256, true, (184041/1000000)⟩⟩, ⟨.polynomial 21, [4, 63, 48], ⟨13, true, (333093/1000000)⟩⟩, ⟨.polynomial 25, [18, 4, 50], ⟨235, true, (396811/1000000)⟩⟩, ⟨.polynomial 27, [2, 59, 8], ⟨125, true, (422727/1000000)⟩⟩, ⟨.polynomial 29, [4, 22, 43], ⟨148, true, (415081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [43, 56, 6, 20, 18, 13, 47], ⟨579, true, (77779/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [43, 53, 68, 9, 19, 14, 47], ⟨569, true, (82279/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [42, 12, 69, 70, 76, 4, 18], ⟨236, true, (86823/500000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (86823/500000)⟩, ⟨569, true, (82279/500000)⟩, ⟨579, true, (77779/500000)⟩, ⟨148, true, (415081/1000000)⟩, ⟨125, true, (422727/1000000)⟩, ⟨235, true, (396811/1000000)⟩, ⟨13, true, (333093/1000000)⟩, ⟨256, true, (184041/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [43, 13, 70, 71, 25, 10, 18], ⟨267, true, (82297/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [43, 60, 66, 25, 5, 58, 53], ⟨157, true, (226871/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [44, 61, 67, 26, 9, 19, 30], ⟨567, true, (88561/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [43, 34, 67, 32, 70, 61, 17], ⟨368, true, (51113/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [39, 2, 16, 60, 62, 55, 7], ⟨478, true, (127189/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [39, 7, 58, 61, 82, 20, 79], ⟨27, true, (132729/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [39, 53, 1, 14, 26, 25, 73], ⟨237, true, (21353/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 54, 55, 5, 80, 13, 79], ⟨37, true, (171253/1000000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (171253/1000000)⟩, ⟨237, true, (21353/125000)⟩, ⟨27, true, (132729/1000000)⟩, ⟨478, true, (127189/1000000)⟩, ⟨368, true, (51113/500000)⟩, ⟨567, true, (88561/500000)⟩, ⟨157, true, (226871/1000000)⟩, ⟨267, true, (82297/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 55, 56, 6, 25, 63, 4], ⟨367, true, (130331/1000000)⟩⟩, ⟨.polynomial 34, [28, 46], ⟨239, true, (270891/1000000)⟩⟩, ⟨.polynomial 36, [81, 78, 11], ⟨59, true, (175279/500000)⟩⟩, ⟨.polynomial 38, [4, 76, 70], ⟨234, true, (44603/125000)⟩⟩, ⟨.polynomial 39, [12, 76, 67], ⟨123, true, (179823/500000)⟩⟩, ⟨.polynomial 40, [77, 12, 43], ⟨127, true, (89449/250000)⟩⟩, ⟨.polynomial 41, [70, 5, 11], ⟨356, true, (400453/1000000)⟩⟩, ⟨.polynomial 42, [71, 68, 17], ⟨359, true, (170779/500000)⟩⟩]
def state29 : List Endpoint := [⟨359, true, (170779/500000)⟩, ⟨356, true, (400453/1000000)⟩, ⟨127, true, (89449/250000)⟩, ⟨123, true, (179823/500000)⟩, ⟨234, true, (44603/125000)⟩, ⟨59, true, (175279/500000)⟩, ⟨239, true, (270891/1000000)⟩, ⟨367, true, (130331/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨359, true, (170779/500000)⟩, ⟨356, true, (400453/1000000)⟩, ⟨127, true, (89449/250000)⟩, ⟨123, true, (179823/500000)⟩, ⟨234, true, (44603/125000)⟩, ⟨59, true, (175279/500000)⟩, ⟨239, true, (270891/1000000)⟩, ⟨37, true, (171253/1000000)⟩, ⟨237, true, (21353/125000)⟩, ⟨27, true, (132729/1000000)⟩, ⟨478, true, (127189/1000000)⟩, ⟨569, true, (82279/500000)⟩, ⟨47, true, (55433/500000)⟩, ⟨456, true, (65879/500000)⟩, ⟨246, true, (4587/20000)⟩, ⟨167, true, (50101/500000)⟩, ⟨146, true, (19491/125000)⟩, ⟨158, false, (8215822039/10000000000)⟩, ⟨148, false, (375343/500000)⟩, ⟨359, false, (739931/1000000)⟩, ⟨135, false, (219029/250000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨129, false, (474914223881/1000000000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨124, false, (874313/1000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨234, false, (82210777077/125000000000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨34, false, (803983143/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (13672476099/25000000000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8786537607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 17, 25, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [61, 5, 58, 57, 28], ⟨25, true, (223103/1000000)⟩⟩, ⟨.polynomial 1, [4, 43, 52, 45, 27], ⟨138, true, (128189/1000000)⟩⟩, ⟨.polynomial 43, [43, 54, 41, 7, 3, 55, 30], ⟨156, true, (36427/250000)⟩⟩, ⟨.polynomial 44, [60, 51, 4, 62, 58, 6, 26], ⟨36, true, (73563/500000)⟩⟩, ⟨.polynomial 45, [49, 6, 40, 12, 45, 53, 25], ⟨257, true, (133141/1000000)⟩⟩, ⟨.polynomial 16, [55, 45, 7, 50, 54, 46, 30], ⟨147, true, (194923/1000000)⟩⟩, ⟨.polynomial 46, [67, 17, 12, 61, 64, 7, 34], ⟨256, true, (36827/200000)⟩⟩, ⟨.polynomial 48, [11, 38, 57, 45, 10, 17, 28], ⟨278, true, (29879/200000)⟩⟩]
def state30 : List Endpoint := [⟨278, true, (29879/200000)⟩, ⟨256, true, (36827/200000)⟩, ⟨147, true, (194923/1000000)⟩, ⟨257, true, (133141/1000000)⟩, ⟨36, true, (73563/500000)⟩, ⟨156, true, (36427/250000)⟩, ⟨138, true, (128189/1000000)⟩, ⟨25, true, (223103/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 21, [4, 62, 47], ⟨13, true, (166563/500000)⟩⟩, ⟨.polynomial 25, [17, 4, 49], ⟨235, true, (79393/200000)⟩⟩, ⟨.polynomial 49, [59, 2, 20], ⟨248, true, (23099/62500)⟩⟩, ⟨.polynomial 27, [4, 59, 8], ⟨125, true, (422843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [42, 55, 24, 19, 17, 12, 46], ⟨579, true, (77783/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [42, 52, 67, 9, 18, 13, 46], ⟨569, true, (164567/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [41, 11, 68, 69, 75, 4, 17], ⟨236, true, (86843/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [42, 12, 69, 70, 24, 10, 17], ⟨267, true, (41153/250000)⟩⟩]
def state31 : List Endpoint := [⟨267, true, (41153/250000)⟩, ⟨236, true, (86843/500000)⟩, ⟨569, true, (164567/1000000)⟩, ⟨579, true, (77783/500000)⟩, ⟨125, true, (422843/1000000)⟩, ⟨248, true, (23099/62500)⟩, ⟨235, true, (79393/200000)⟩, ⟨13, true, (166563/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [42, 59, 65, 24, 4, 57, 52], ⟨157, true, (226887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [43, 60, 66, 25, 10, 18, 30], ⟨567, true, (177159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [43, 58, 13, 26, 7, 60, 53], ⟨478, true, (63597/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [43, 35, 67, 33, 70, 61, 17], ⟨368, true, (10223/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [39, 7, 57, 60, 81, 19, 78], ⟨27, true, (13273/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [39, 52, 2, 15, 25, 24, 72], ⟨237, true, (170863/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 53, 54, 5, 79, 13, 78], ⟨37, true, (21407/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 54, 55, 6, 24, 62, 3], ⟨367, true, (130351/1000000)⟩⟩]
def state32 : List Endpoint := [⟨367, true, (130351/1000000)⟩, ⟨37, true, (21407/125000)⟩, ⟨237, true, (170863/1000000)⟩, ⟨27, true, (13273/100000)⟩, ⟨368, true, (10223/100000)⟩, ⟨478, true, (63597/500000)⟩, ⟨567, true, (177159/1000000)⟩, ⟨157, true, (226887/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 34, [27, 46], ⟨239, true, (270989/1000000)⟩⟩, ⟨.polynomial 36, [80, 77, 11], ⟨59, true, (350567/1000000)⟩⟩, ⟨.polynomial 38, [4, 75, 69], ⟨234, true, (356863/1000000)⟩⟩, ⟨.polynomial 39, [12, 75, 66], ⟨123, true, (179843/500000)⟩⟩, ⟨.polynomial 40, [76, 12, 43], ⟨127, true, (178907/500000)⟩⟩, ⟨.polynomial 41, [69, 5, 11], ⟨356, true, (40051/100000)⟩⟩, ⟨.polynomial 42, [70, 67, 17], ⟨359, true, (170783/500000)⟩⟩, ⟨.polynomial 1, [3, 73, 82, 75, 57], ⟨138, true, (25639/200000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (25639/200000)⟩, ⟨359, true, (170783/500000)⟩, ⟨356, true, (40051/100000)⟩, ⟨127, true, (178907/500000)⟩, ⟨123, true, (179843/500000)⟩, ⟨234, true, (356863/1000000)⟩, ⟨59, true, (350567/1000000)⟩, ⟨239, true, (270989/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨138, true, (25639/200000)⟩, ⟨359, true, (170783/500000)⟩, ⟨356, true, (40051/100000)⟩, ⟨127, true, (178907/500000)⟩, ⟨123, true, (179843/500000)⟩, ⟨234, true, (356863/1000000)⟩, ⟨59, true, (350567/1000000)⟩, ⟨239, true, (270989/1000000)⟩, ⟨37, true, (21407/125000)⟩, ⟨237, true, (170863/1000000)⟩, ⟨27, true, (13273/100000)⟩, ⟨478, true, (63597/500000)⟩, ⟨569, true, (164567/1000000)⟩, ⟨456, true, (65879/500000)⟩, ⟨246, true, (4587/20000)⟩, ⟨167, true, (50101/500000)⟩, ⟨146, true, (19491/125000)⟩, ⟨158, false, (8215822039/10000000000)⟩, ⟨148, false, (375343/500000)⟩, ⟨135, false, (219029/250000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨124, false, (874313/1000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨234, false, (82210777077/125000000000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨34, false, (803983143/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8786537607/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 18, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 43, [39, 49, 37, 6, 2, 50, 26], ⟨156, true, (29143/200000)⟩⟩, ⟨.polynomial 44, [54, 46, 3, 56, 53, 5, 22], ⟨36, true, (147137/1000000)⟩⟩, ⟨.polynomial 45, [44, 5, 36, 11, 41, 48, 22], ⟨257, true, (133149/1000000)⟩⟩, ⟨.polynomial 14, [59, 41, 49, 56, 13, 45, 26], ⟨47, true, (110867/1000000)⟩⟩, ⟨.polynomial 16, [51, 42, 7, 46, 50, 43, 27], ⟨147, true, (97463/500000)⟩⟩, ⟨.polynomial 46, [62, 17, 12, 57, 59, 7, 31], ⟨256, true, (184167/1000000)⟩⟩, ⟨.polynomial 48, [11, 35, 53, 42, 10, 17, 26], ⟨278, true, (149407/1000000)⟩⟩, ⟨.polynomial 25, [16, 4, 45], ⟨235, true, (99253/250000)⟩⟩]
def state34 : List Endpoint := [⟨235, true, (99253/250000)⟩, ⟨278, true, (149407/1000000)⟩, ⟨256, true, (184167/1000000)⟩, ⟨147, true, (97463/500000)⟩, ⟨47, true, (110867/1000000)⟩, ⟨257, true, (133149/1000000)⟩, ⟨36, true, (147137/1000000)⟩, ⟨156, true, (29143/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 49, [54, 1, 19], ⟨248, true, (369601/1000000)⟩⟩, ⟨.polynomial 27, [3, 54, 8], ⟨125, true, (211441/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [38, 51, 6, 18, 16, 11, 42], ⟨579, true, (9723/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [38, 48, 62, 9, 17, 12, 42], ⟨569, true, (164569/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [37, 11, 63, 64, 69, 4, 16], ⟨236, true, (173699/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [38, 12, 64, 65, 23, 10, 16], ⟨267, true, (164617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [38, 55, 60, 23, 4, 53, 48], ⟨157, true, (226893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [39, 56, 61, 24, 9, 17, 28], ⟨567, true, (177171/1000000)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (177171/1000000)⟩, ⟨157, true, (226893/1000000)⟩, ⟨267, true, (164617/1000000)⟩, ⟨236, true, (173699/1000000)⟩, ⟨569, true, (164569/1000000)⟩, ⟨579, true, (9723/62500)⟩, ⟨125, true, (211441/500000)⟩, ⟨248, true, (369601/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [39, 54, 13, 25, 7, 56, 49], ⟨478, true, (31799/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [39, 33, 62, 31, 65, 57, 17], ⟨368, true, (12779/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [36, 47, 1, 13, 23, 22, 66], ⟨237, true, (42719/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 48, 49, 4, 21, 56, 1], ⟨367, true, (65179/500000)⟩⟩, ⟨.polynomial 36, [72, 69, 8], ⟨59, true, (350569/1000000)⟩⟩, ⟨.polynomial 38, [2, 67, 62], ⟨234, true, (89219/250000)⟩⟩, ⟨.polynomial 39, [9, 67, 59], ⟨123, true, (359699/1000000)⟩⟩, ⟨.polynomial 40, [68, 9, 38], ⟨127, true, (357819/1000000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (357819/1000000)⟩, ⟨123, true, (359699/1000000)⟩, ⟨234, true, (89219/250000)⟩, ⟨59, true, (350569/1000000)⟩, ⟨367, true, (65179/500000)⟩, ⟨237, true, (42719/250000)⟩, ⟨368, true, (12779/125000)⟩, ⟨478, true, (31799/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨127, true, (357819/1000000)⟩, ⟨123, true, (359699/1000000)⟩, ⟨234, true, (89219/250000)⟩, ⟨59, true, (350569/1000000)⟩, ⟨367, true, (65179/500000)⟩, ⟨237, true, (42719/250000)⟩, ⟨478, true, (31799/250000)⟩, ⟨567, true, (177171/1000000)⟩, ⟨579, true, (9723/62500)⟩, ⟨147, true, (97463/500000)⟩, ⟨148, false, (375343/500000)⟩, ⟨135, false, (219029/250000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨125, false, (824466309907/1000000000000)⟩, ⟨235, false, (94029/125000)⟩, ⟨15, false, (82211001947/125000000000)⟩, ⟨39, false, (413344839073/500000000000)⟩, ⟨13, false, (82211001947/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125687/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (136053/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (30971/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 8, 13, 19, 42, 43, 44, 45, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 41, [26, 4, 7], ⟨356, true, (400529/1000000)⟩⟩, ⟨.polynomial 42, [27, 24, 9], ⟨359, true, (5337/15625)⟩⟩, ⟨.polynomial 43, [29, 39, 27, 5, 1, 40, 18], ⟨156, true, (72859/500000)⟩⟩, ⟨.polynomial 44, [44, 36, 2, 45, 43, 4, 16], ⟨36, true, (147141/1000000)⟩⟩, ⟨.polynomial 45, [34, 4, 26, 9, 31, 38, 16], ⟨257, true, (4161/31250)⟩⟩, ⟨.polynomial 48, [7, 23, 40, 29, 6, 11, 17], ⟨278, true, (149411/1000000)⟩⟩, ⟨.polynomial 21, [2, 45, 31], ⟨13, true, (333141/1000000)⟩⟩, ⟨.polynomial 23, [47, 46, 4], ⟨15, true, (165859/500000)⟩⟩]
def state37 : List Endpoint := [⟨15, true, (165859/500000)⟩, ⟨13, true, (333141/1000000)⟩, ⟨278, true, (149411/1000000)⟩, ⟨257, true, (4161/31250)⟩, ⟨36, true, (147141/1000000)⟩, ⟨156, true, (72859/500000)⟩, ⟨359, true, (5337/15625)⟩, ⟨356, true, (400529/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [13, 3, 34], ⟨235, true, (99257/250000)⟩⟩, ⟨.polynomial 49, [43, 3, 15], ⟨248, true, (369607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [27, 35, 49, 6, 13, 8, 30], ⟨569, true, (16457/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [26, 8, 50, 51, 54, 2, 12], ⟨236, true, (173703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [26, 38, 7, 17, 2, 40, 33], ⟨478, true, (127197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [23, 31, 0, 22, 15, 14, 49], ⟨237, true, (534/3125)⟩⟩, ⟨.polynomial 36, [54, 51, 3], ⟨59, true, (35057/100000)⟩⟩, ⟨.polynomial 38, [1, 49, 44], ⟨234, true, (4461/12500)⟩⟩]
def state38 : List Endpoint := [⟨234, true, (4461/12500)⟩, ⟨59, true, (35057/100000)⟩, ⟨237, true, (534/3125)⟩, ⟨478, true, (127197/1000000)⟩, ⟨236, true, (173703/1000000)⟩, ⟨569, true, (16457/100000)⟩, ⟨248, true, (369607/1000000)⟩, ⟨235, true, (99257/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨234, true, (4461/12500)⟩, ⟨59, true, (35057/100000)⟩, ⟨478, true, (127197/1000000)⟩, ⟨236, true, (173703/1000000)⟩, ⟨15, true, (165859/500000)⟩, ⟨13, true, (333141/1000000)⟩, ⟨135, false, (219029/250000)⟩, ⟨134, false, (874313/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (55581231087/100000000000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (136053/250000)⟩]
theorem retainChecked39 : references state38 [0, 1, 3, 4, 8, 9, 27, 28, 34, 35, 36, 40, 41, 42, 44, 47, 48, 49, 50, 51, 55, 56, 57] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [3, 17, 12], ⟨123, true, (359703/1000000)⟩⟩, ⟨.polynomial 50, [23, 9, 5, 12, 6, 10, 7], ⟨78, true, (128343/1000000)⟩⟩, ⟨.polynomial 48, [2, 10, 21, 13, 1, 4, 9], ⟨278, true, (37353/250000)⟩⟩, ⟨.polynomial 49, [21, 0, 5], ⟨248, true, (369609/1000000)⟩⟩]
def state39 : List Endpoint := [⟨248, true, (369609/1000000)⟩, ⟨278, true, (37353/250000)⟩, ⟨78, true, (128343/1000000)⟩, ⟨123, true, (359703/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-35057/100000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-359703/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-369609/1000000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-128343/1000000),[])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor18 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (35057/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((35057/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (359703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((359703/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (369609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((369609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (128343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((128343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation17.terms (by simpa [CoordinateRelation17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((123627/1000000),(462277/1000000)), ((15487/125000),(464663/1000000)), ((545499/1000000),(109513/125000)), ((545499/1000000),(874251/1000000)), ((545499/1000000),(109513/125000)), ((282959/500000),(874251/1000000)), ((15487/125000),(189511/500000)), ((353709/1000000),(644469/1000000)), ((60347/125000),(12236/15625)), ((25197/100000),(275831/500000)), ((358073/500000),1), ((123627/1000000),(226187/500000)), ((34147/250000),(476081/1000000)), ((23117/31250),1)]

def box0 : Box := [((123627/1000000),(462361/1000000)), ((30971/250000),(7261/15625)), ((136053/250000),(219029/250000)), ((545499/1000000),(874313/1000000)), ((136053/250000),(219029/250000)), ((282951/500000),(874251/1000000)), ((15487/125000),(94839/250000)), ((353693/1000000),(322267/500000)), ((24059/50000),(195779/250000)), ((250417/1000000),(551753/1000000)), ((357513/500000),1), ((123627/1000000),(452441/1000000)), ((34137/250000),(476093/1000000)), ((739709/1000000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(476093/1000000)⟩, ⟨1,1,false,(7261/15625)⟩, ⟨2,3,true,(545499/1000000)⟩, ⟨2,11,false,(452441/1000000)⟩, ⟨3,12,true,(34137/250000)⟩, ⟨4,5,false,(874251/1000000)⟩, ⟨4,13,true,(739709/1000000)⟩, ⟨5,6,true,(15487/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123627/1000000),(462277/1000000)), ((30971/250000),(7261/15625)), ((136053/250000),(219029/250000)), ((545499/1000000),(874251/1000000)), ((136053/250000),(219029/250000)), ((282951/500000),(874251/1000000)), ((15487/125000),(94761/250000)), ((353709/1000000),(644469/1000000)), ((241371/500000),(195779/250000)), ((25197/100000),(275863/500000)), ((357513/500000),1), ((123627/1000000),(452441/1000000)), ((34137/250000),(476093/1000000)), ((739709/1000000),1)]
def cutGroup1 : List Cut := [⟨6,7,false,(644469/1000000)⟩, ⟨7,9,true,(25197/100000)⟩, ⟨8,0,false,(462277/1000000)⟩, ⟨8,7,true,(353709/1000000)⟩, ⟨9,8,true,(241371/500000)⟩, ⟨9,9,false,(275863/500000)⟩, ⟨10,6,false,(94761/250000)⟩, ⟨11,3,false,(874251/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123627/1000000),(462277/1000000)), ((15487/125000),(464663/1000000)), ((545499/1000000),(109513/125000)), ((545499/1000000),(874251/1000000)), ((545499/1000000),(109513/125000)), ((282959/500000),(874251/1000000)), ((15487/125000),(94761/250000)), ((353709/1000000),(644469/1000000)), ((241371/500000),(195779/250000)), ((25197/100000),(275863/500000)), ((357513/500000),1), ((123627/1000000),(452441/1000000)), ((34137/250000),(476081/1000000)), ((739709/1000000),1)]
def cutGroup2 : List Cut := [⟨12,2,false,(109513/125000)⟩, ⟨13,4,false,(109513/125000)⟩, ⟨14,1,true,(15487/125000)⟩, ⟨15,5,true,(282959/500000)⟩, ⟨16,4,true,(545499/1000000)⟩, ⟨17,2,true,(545499/1000000)⟩, ⟨0,12,false,(476081/1000000)⟩, ⟨1,1,false,(464663/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123627/1000000),(462277/1000000)), ((15487/125000),(464663/1000000)), ((545499/1000000),(109513/125000)), ((545499/1000000),(874251/1000000)), ((545499/1000000),(109513/125000)), ((282959/500000),(874251/1000000)), ((15487/125000),(189511/500000)), ((353709/1000000),(644469/1000000)), ((60347/125000),(12236/15625)), ((25197/100000),(275837/500000)), ((358073/500000),1), ((123627/1000000),(226187/500000)), ((34147/250000),(476081/1000000)), ((23117/31250),1)]
def cutGroup3 : List Cut := [⟨2,11,false,(226187/500000)⟩, ⟨3,12,true,(34147/250000)⟩, ⟨18,10,true,(358073/500000)⟩, ⟨4,13,true,(23117/31250)⟩, ⟨9,8,true,(60347/125000)⟩, ⟨9,9,false,(275837/500000)⟩, ⟨10,6,false,(189511/500000)⟩, ⟨19,8,false,(12236/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨9,9,false,(275831/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  exact coordinate_bounds p hbox hs hstate39


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmpmmmpp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmmppm
