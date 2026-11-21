module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmpmmmm

/-! The scalar contradiction of the RE/HA route Rmmmpmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmmmmp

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,2) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-12103333311/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2621591171/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-922906965747/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((828453015559/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((10289883411/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((5056200279/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-109346981267/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-926071791/7812500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-76853782833/1100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4602292557/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((46203603/800000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((32871398747/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((4247133833/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-4745905377/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,6,8) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht14 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨578, false, (62843681647/125000000000)⟩, ⟨457, false, (7056351037/20000000000)⟩, ⟨145, false, (444943/1000000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨136, false, (154366546477/250000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨134, false, (214551083747/250000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨15, false, (19791385893/31250000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨39, false, (573904244049/687500000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨27, false, (184406369847/500000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (555057/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨34, true, (91521097253/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (62843681647/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((62843681647/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (7056351037/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((7056351037/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (444943/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((444943/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (75798070777/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((75798070777/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (154366546477/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((154366546477/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (441292411/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((441292411/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (214551083747/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((214551083747/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (17760747793/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((17760747793/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (875499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875499/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (102738677113/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((102738677113/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (126664568823/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((126664568823/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (159128969577/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((159128969577/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (149423/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((149423/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (149423/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((149423/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (126688439973/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((126688439973/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (23343/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((23343/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (437767/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((437767/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (19791385893/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((19791385893/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (144677/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((144677/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (23343/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((23343/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (636531451313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((636531451313/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (573904244049/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((573904244049/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (86865806551/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((86865806551/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (184406369847/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((184406369847/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (406705089/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((406705089/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (178338210969/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-178338210969/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (141652349687/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-141652349687/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (11116759797/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-11116759797/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (90871030423/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-90871030423/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (555057/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-555057/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (2791592001/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2791592001/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (91521097253/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-91521097253/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (22261322887/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-22261322887/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (178075010091/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-178075010091/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(-1,[25, 578]), (1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,5,7⟩
def clause : Clause := [[(-1,[28, 578]), (1,[58, 278]), (-1,[78, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [[(-1,[258, 678]), (1,[268, 578]), (-1,[278, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 5 6 7 8
def clause : Clause := [[(1,[567, 248]), (-1,[678, 245]), (-1,[578, 246]), (-1,[568, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(-1,[137, 259]), (1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 2 5 8
def clause : Clause := [[(-1,[25, 678]), (-1,[258, 67]), (1,[58, 267]), (-1,[28, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,8)
def clause : Clause := [[(1,[235]), (-1,[258]), (-1,[238]), (1,[358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (2,6,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (-1,[(0,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 5 0 1 6 7
def clause : Clause := [[(-1,[16, 257]), (-1,[167, 25]), (-1,[67, 125]), (1,[17, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,2,1,7,8⟩
def clause : Clause := [[(-1,[125, 578]), (-1,[257, 158]), (1,[258, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,2,4,5,8⟩
def clause : Clause := [[(-1,[247, 578]), (-1,[257, 478]), (1,[278, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 6 2 5 1 7
def clause : Clause := [[(-1,[125, 67]), (-1,[157, 26]), (1,[127, 56]), (-1,[257, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 8 3 5 7 9
def clause : Clause := [[(1,[357, 289]), (-1,[579, 238]), (-1,[379, 258]), (-1,[359, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 7 2 3 5 8
def clause : Clause := [[(-1,[235, 678]), (-1,[358, 267]), (1,[258, 367]), (-1,[238, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,4,5,1)
def clause : Clause := [[(-1,[45]), (-1,[15]), (1,[14]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (-1,[467, 125]), (1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(-1,[24]), (-1,[47]), (1,[27]), (1,[247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 5) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 25], ⟨267, false, (11103/50000)⟩⟩, ⟨.polynomial 1, [17, 66, 28], ⟨78, false, (251767/500000)⟩⟩, ⟨.polynomial 2, [9, 49, 45], ⟨456, false, (258019/1000000)⟩⟩, ⟨.polynomial 3, [78, 54, 76, 62, 16], ⟨28, true, (27139/250000)⟩⟩, ⟨.polynomial 4, [78, 35, 71, 59, 22], ⟨247, true, (2091/20000)⟩⟩, ⟨.polynomial 5, [62, 52, 61, 53, 19], ⟨146, true, (91691/500000)⟩⟩, ⟨.polynomial 6, [79, 33, 70, 58, 15], ⟨57, true, (6949/50000)⟩⟩, ⟨.polynomial 7, [65, 36, 61, 41, 9], ⟨259, true, (134289/1000000)⟩⟩]
def state0 : List Endpoint := [⟨259, true, (134289/1000000)⟩, ⟨57, true, (6949/50000)⟩, ⟨146, true, (91691/500000)⟩, ⟨247, true, (2091/20000)⟩, ⟨28, true, (27139/250000)⟩, ⟨456, false, (258019/1000000)⟩, ⟨78, false, (251767/500000)⟩, ⟨267, false, (11103/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 37, 52, 42, 10], ⟨359, true, (87247/500000)⟩⟩, ⟨.polynomial 9, [57, 35, 50, 3, 13], ⟨147, true, (132147/1000000)⟩⟩, ⟨.polynomial 10, [66, 53, 63, 57, 7], ⟨236, true, (134083/1000000)⟩⟩, ⟨.polynomial 11, [78, 38, 4, 42, 12], ⟨78, true, (45861/250000)⟩⟩, ⟨.polynomial 11, [79, 39, 5, 43, 10], ⟨457, true, (16067/125000)⟩⟩, ⟨.polynomial 12, [9, 55, 77, 72, 22], ⟨38, true, (7211/62500)⟩⟩, ⟨.polynomial 13, [10, 41, 2, 65, 30], ⟨278, true, (180001/1000000)⟩⟩, ⟨.polynomial 14, [79, 40, 3, 43, 15], ⟨68, true, (20289/125000)⟩⟩]
def state1 : List Endpoint := [⟨68, true, (20289/125000)⟩, ⟨278, true, (180001/1000000)⟩, ⟨38, true, (7211/62500)⟩, ⟨457, true, (16067/125000)⟩, ⟨78, true, (45861/250000)⟩, ⟨236, true, (134083/1000000)⟩, ⟨147, true, (132147/1000000)⟩, ⟨359, true, (87247/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [67, 41, 1, 44, 16], ⟨268, true, (6467/40000)⟩⟩, ⟨.polynomial 16, [53, 92, 60, 91, 64, 90, 24], ⟨26, true, (47039/500000)⟩⟩, ⟨.polynomial 17, [43, 76, 45, 74, 46, 13, 28], ⟨567, true, (97291/1000000)⟩⟩, ⟨.polynomial 18, [89, 71, 65, 92, 86, 79, 30], ⟨37, true, (172313/1000000)⟩⟩, ⟨.polynomial 19, [88, 72, 10, 93, 87, 74, 31], ⟨17, true, (26169/200000)⟩⟩, ⟨.polynomial 20, [88, 72, 52, 94, 87, 73, 32], ⟨78, true, (3441/15625)⟩⟩, ⟨.polynomial 21, [63, 14, 60, 76, 62, 74, 35], ⟨179, true, (96691/1000000)⟩⟩, ⟨.polynomial 22, [96, 55, 87, 79, 19, 59, 32], ⟨46, true, (110961/1000000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (110961/1000000)⟩, ⟨179, true, (96691/1000000)⟩, ⟨78, true, (3441/15625)⟩, ⟨17, true, (26169/200000)⟩, ⟨37, true, (172313/1000000)⟩, ⟨567, true, (97291/1000000)⟩, ⟨26, true, (47039/500000)⟩, ⟨268, true, (6467/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [97, 55, 75, 91, 20, 11, 40], ⟨247, true, (29281/200000)⟩⟩, ⟨.polynomial 24, [98, 50, 76, 87, 21, 6, 41], ⟨267, true, (104697/1000000)⟩⟩, ⟨.polynomial 25, [95, 51, 68, 88, 12, 7, 42], ⟨367, true, (101761/1000000)⟩⟩, ⟨.polynomial 26, [76, 53, 64, 0, 71, 60, 33], ⟨567, true, (1676/15625)⟩⟩, ⟨.polynomial 27, [95, 21, 15], ⟨45, true, (90129/250000)⟩⟩, ⟨.polynomial 28, [96, 8, 19], ⟨14, true, (44499/125000)⟩⟩, ⟨.polynomial 29, [23, 92, 2], ⟨56, true, (84811/250000)⟩⟩, ⟨.polynomial 30, [20, 87, 78], ⟨234, true, (320083/1000000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (320083/1000000)⟩, ⟨56, true, (84811/250000)⟩, ⟨14, true, (44499/125000)⟩, ⟨45, true, (90129/250000)⟩, ⟨567, true, (1676/15625)⟩, ⟨367, true, (101761/1000000)⟩, ⟨267, true, (104697/1000000)⟩, ⟨247, true, (29281/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [91, 83, 37], ⟨235, true, (345707/1000000)⟩⟩, ⟨.polynomial 32, [8, 85, 20], ⟨245, true, (367941/1000000)⟩⟩, ⟨.polynomial 33, [90, 17, 66], ⟨248, true, (13907/40000)⟩⟩, ⟨.polynomial 34, [87, 9, 7], ⟨256, true, (304961/1000000)⟩⟩, ⟨.polynomial 35, [83, 9, 69], ⟨347, true, (287761/1000000)⟩⟩, ⟨.polynomial 36, [78, 75, 14], ⟨139, true, (282691/1000000)⟩⟩, ⟨.polynomial 37, [10, 66, 63], ⟨578, true, (18329/62500)⟩⟩, ⟨.polynomial 38, [38, 62], ⟨26, false, (86813/250000)⟩⟩]
def state4 : List Endpoint := [⟨26, false, (86813/250000)⟩, ⟨578, true, (18329/62500)⟩, ⟨139, true, (282691/1000000)⟩, ⟨347, true, (287761/1000000)⟩, ⟨256, true, (304961/1000000)⟩, ⟨248, true, (13907/40000)⟩, ⟨245, true, (367941/1000000)⟩, ⟨235, true, (345707/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [10, 60], ⟨15, true, (67243/500000)⟩⟩, ⟨.polynomial 40, [4, 48], ⟨357, true, (81431/500000)⟩⟩, ⟨.polynomial 41, [90], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 42, [92], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 2, 37, 24, 107, 6, 73], ⟨179, true, (123349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [66, 83, 106, 25, 16, 94, 79], ⟨457, true, (5741/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [66, 0, 39, 113, 121, 14, 13], ⟨237, true, (89751/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [67, 1, 40, 114, 29, 103, 11], ⟨267, true, (124211/1000000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (124211/1000000)⟩, ⟨237, true, (89751/500000)⟩, ⟨457, true, (5741/40000)⟩, ⟨179, true, (123349/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (81431/500000)⟩, ⟨15, true, (67243/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨267, true, (124211/1000000)⟩, ⟨237, true, (89751/500000)⟩, ⟨457, true, (5741/40000)⟩, ⟨179, true, (123349/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (81431/500000)⟩, ⟨15, true, (67243/500000)⟩, ⟨26, false, (86813/250000)⟩, ⟨578, true, (18329/62500)⟩, ⟨347, true, (287761/1000000)⟩, ⟨256, true, (304961/1000000)⟩, ⟨248, true, (13907/40000)⟩, ⟨245, true, (367941/1000000)⟩, ⟨235, true, (345707/1000000)⟩, ⟨234, true, (320083/1000000)⟩, ⟨56, true, (84811/250000)⟩, ⟨14, true, (44499/125000)⟩, ⟨247, true, (29281/200000)⟩, ⟨46, true, (110961/1000000)⟩, ⟨78, true, (3441/15625)⟩, ⟨17, true, (26169/200000)⟩, ⟨37, true, (172313/1000000)⟩, ⟨268, true, (6467/40000)⟩, ⟨68, true, (20289/125000)⟩, ⟨38, true, (7211/62500)⟩, ⟨359, true, (87247/500000)⟩, ⟨259, true, (134289/1000000)⟩, ⟨57, true, (6949/50000)⟩, ⟨146, true, (91691/500000)⟩, ⟨28, true, (27139/250000)⟩, ⟨267, false, (11103/50000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨15, false, (19791385893/31250000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (555057/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24, 26, 27, 28, 31, 32, 34, 39, 40, 41, 42, 44, 47, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 104, 105, 107, 110, 111, 112, 115, 117, 119, 120, 121, 122, 123] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [47, 2, 28, 81, 30, 12, 72], ⟨278, true, (246301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [46, 57, 25, 20, 88, 16, 78], ⟨236, true, (8997/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, false⟩, [45, 54, 26, 18, 46, 44], ⟨16, false, (646563/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 0,2, true⟩, [0, 54, 81, 24, 52, 11], ⟨27, false, (73539/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [45, 72, 79, 2, 17, 74], ⟨456, true, (94981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [46, 73, 80, 3, 32, 31, 63], ⟨569, true, (55513/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [45, 67, 77, 7, 19, 76, 64], ⟨457, true, (150377/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [46, 68, 78, 8, 18, 72, 1], ⟨567, true, (24743/200000)⟩⟩]
def state6 : List Endpoint := [⟨567, true, (24743/200000)⟩, ⟨457, true, (150377/1000000)⟩, ⟨569, true, (55513/500000)⟩, ⟨456, true, (94981/1000000)⟩, ⟨27, false, (73539/250000)⟩, ⟨16, false, (646563/1000000)⟩, ⟨236, true, (8997/62500)⟩, ⟨278, true, (246301/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [46, 1, 81, 26, 92, 25, 15], ⟨17, true, (140967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [47, 2, 82, 27, 85, 83], ⟨127, true, (164703/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [47, 66, 33, 85, 93, 91, 30], ⟨67, true, (55841/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,8, true⟩, [47, 20, 10, 84, 41, 54], ⟨78, false, (85067/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,1, false⟩, [48, 21, 11, 85, 86, 66], ⟨157, true, (42513/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [49, 22, 12, 86, 49], ⟨578, false, (482609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [48, 9, 79, 82, 101, 100, 99], ⟨26, true, (128641/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 2, 78, 21, 102, 100, 99], ⟨27, true, (4159/40000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (4159/40000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨578, false, (482609/1000000)⟩, ⟨157, true, (42513/250000)⟩, ⟨78, false, (85067/200000)⟩, ⟨67, true, (55841/500000)⟩, ⟨127, true, (164703/1000000)⟩, ⟨17, true, (140967/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [2, 66, 68, 8, 98, 38, 41], ⟨36, true, (26463/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [3, 67, 69, 9, 97, 37], ⟨68, true, (176173/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [4, 68, 70, 10, 32, 19, 95], ⟨236, true, (79183/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,8, false⟩, [5, 69, 71, 11, 91, 18], ⟨268, true, (90599/500000)⟩⟩, ⟨.polynomial 43, [9, 70], ⟨58, true, (177883/250000)⟩⟩, ⟨.polynomial 0, [21, 71], ⟨258, true, (724061/1000000)⟩⟩, ⟨.polynomial 44, [5, 41, 90], ⟨34, true, (83133/200000)⟩⟩, ⟨.polynomial 45, [42, 5, 79], ⟨48, true, (190067/500000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (190067/500000)⟩, ⟨34, true, (83133/200000)⟩, ⟨258, true, (724061/1000000)⟩, ⟨58, true, (177883/250000)⟩, ⟨268, true, (90599/500000)⟩, ⟨236, true, (79183/500000)⟩, ⟨68, true, (176173/1000000)⟩, ⟨36, true, (26463/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨48, true, (190067/500000)⟩, ⟨34, true, (83133/200000)⟩, ⟨258, true, (724061/1000000)⟩, ⟨58, true, (177883/250000)⟩, ⟨268, true, (90599/500000)⟩, ⟨236, true, (79183/500000)⟩, ⟨27, true, (4159/40000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨578, false, (482609/1000000)⟩, ⟨78, false, (85067/200000)⟩, ⟨67, true, (55841/500000)⟩, ⟨127, true, (164703/1000000)⟩, ⟨17, true, (140967/1000000)⟩, ⟨567, true, (24743/200000)⟩, ⟨457, true, (150377/1000000)⟩, ⟨456, true, (94981/1000000)⟩, ⟨27, false, (73539/250000)⟩, ⟨278, true, (246301/1000000)⟩, ⟨237, true, (89751/500000)⟩, ⟨179, true, (123349/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (81431/500000)⟩, ⟨347, true, (287761/1000000)⟩, ⟨247, true, (29281/200000)⟩, ⟨78, true, (3441/15625)⟩, ⟨146, true, (91691/500000)⟩, ⟨267, false, (11103/50000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨15, false, (19791385893/31250000000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 23, 25, 27, 28, 29, 30, 34, 42, 44, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 97, 98, 99, 101, 103, 105, 106, 108, 109, 110, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [12, 10, 46], ⟨16, true, (345649/1000000)⟩⟩, ⟨.polynomial 47, [6, 68, 64], ⟨234, true, (172183/500000)⟩⟩, ⟨.polynomial 48, [20, 67, 24], ⟨235, true, (108841/250000)⟩⟩, ⟨.polynomial 49, [27, 68, 17], ⟨245, true, (194891/500000)⟩⟩, ⟨.polynomial 50, [36, 8, 51], ⟨256, false, (8558/15625)⟩⟩, ⟨.polynomial 2, [68, 65, 20], ⟨345, true, (280981/1000000)⟩⟩, ⟨.polynomial 51, [64, 62, 25], ⟨139, true, (309349/1000000)⟩⟩, ⟨.polynomial 52, [20, 54, 52], ⟨578, true, (61943/200000)⟩⟩]
def state9 : List Endpoint := [⟨578, true, (61943/200000)⟩, ⟨139, true, (309349/1000000)⟩, ⟨345, true, (280981/1000000)⟩, ⟨256, false, (8558/15625)⟩, ⟨245, true, (194891/500000)⟩, ⟨235, true, (108841/250000)⟩, ⟨234, true, (172183/500000)⟩, ⟨16, true, (345649/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [83, 10, 81, 76, 44], ⟨28, true, (56149/500000)⟩⟩, ⟨.polynomial 53, [7, 69, 6, 72, 39], ⟨236, true, (81657/500000)⟩⟩, ⟨.polynomial 54, [6, 73, 77, 4, 47], ⟨456, true, (98479/1000000)⟩⟩, ⟨.polynomial 6, [84, 3, 14, 76, 43], ⟨57, true, (147619/1000000)⟩⟩, ⟨.polynomial 7, [8, 60, 78, 65, 33], ⟨259, true, (228933/1000000)⟩⟩, ⟨.polynomial 8, [7, 61, 74, 66, 34], ⟨359, true, (254327/1000000)⟩⟩, ⟨.polynomial 55, [78, 62, 7, 69, 34], ⟨149, true, (75147/500000)⟩⟩, ⟨.polynomial 11, [85, 7, 3, 65, 24], ⟨457, true, (3291/20000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (3291/20000)⟩, ⟨149, true, (75147/500000)⟩, ⟨359, true, (254327/1000000)⟩, ⟨259, true, (228933/1000000)⟩, ⟨57, true, (147619/1000000)⟩, ⟨456, true, (98479/1000000)⟩, ⟨236, true, (81657/500000)⟩, ⟨28, true, (56149/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [7, 75, 19, 84, 48], ⟨38, true, (11863/100000)⟩⟩, ⟨.polynomial 14, [20, 62, 42, 64, 25], ⟨68, true, (179551/1000000)⟩⟩, ⟨.polynomial 15, [20, 63, 35, 65, 26], ⟨268, true, (186991/1000000)⟩⟩, ⟨.polynomial 17, [64, 15, 11, 86, 66, 43, 52], ⟨567, true, (15527/125000)⟩⟩, ⟨.polynomial 18, [21, 85, 43, 93, 90, 17, 54], ⟨37, true, (102427/500000)⟩⟩, ⟨.polynomial 20, [91, 23, 71, 94, 21, 86, 55], ⟨78, true, (7481/31250)⟩⟩, ⟨.polynomial 56, [21, 87, 68, 95, 32, 88, 17], ⟨17, true, (81523/500000)⟩⟩, ⟨.polynomial 57, [71, 47, 8, 88, 76, 34, 44], ⟨279, true, (14023/100000)⟩⟩]
def state11 : List Endpoint := [⟨279, true, (14023/100000)⟩, ⟨17, true, (81523/500000)⟩, ⟨78, true, (7481/31250)⟩, ⟨37, true, (102427/500000)⟩, ⟨567, true, (15527/125000)⟩, ⟨268, true, (186991/1000000)⟩, ⟨68, true, (179551/1000000)⟩, ⟨38, true, (11863/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [97, 74, 26, 94, 15, 8, 63], ⟨247, true, (77383/500000)⟩⟩, ⟨.polynomial 58, [99, 72, 92, 28, 32, 79, 57], ⟨46, true, (23043/200000)⟩⟩, ⟨.polynomial 24, [99, 71, 28, 36, 17, 6, 65], ⟨267, true, (127209/1000000)⟩⟩, ⟨.polynomial 25, [98, 72, 86, 37, 10, 7, 66], ⟨367, true, (27931/250000)⟩⟩, ⟨.polynomial 29, [16, 38, 8], ⟨56, true, (383517/1000000)⟩⟩, ⟨.polynomial 30, [19, 96, 92], ⟨234, true, (174657/500000)⟩⟩, ⟨.polynomial 32, [5, 95, 14], ⟨245, true, (103079/250000)⟩⟩, ⟨.polynomial 33, [98, 12, 82], ⟨248, true, (372991/1000000)⟩⟩]
def state12 : List Endpoint := [⟨248, true, (372991/1000000)⟩, ⟨245, true, (103079/250000)⟩, ⟨234, true, (174657/500000)⟩, ⟨56, true, (383517/1000000)⟩, ⟨367, true, (27931/250000)⟩, ⟨267, true, (127209/1000000)⟩, ⟨46, true, (23043/200000)⟩, ⟨247, true, (77383/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [97, 5, 12], ⟨256, true, (13777/40000)⟩⟩, ⟨.polynomial 59, [96, 93, 22], ⟨345, true, (284479/1000000)⟩⟩, ⟨.polynomial 35, [97, 6, 86], ⟨347, true, (74431/250000)⟩⟩, ⟨.polynomial 37, [15, 82, 80], ⟨578, true, (38777/125000)⟩⟩, ⟨.polynomial 38, [63, 52], ⟨26, false, (155841/500000)⟩⟩, ⟨.polynomial 40, [2, 67], ⟨357, true, (168501/1000000)⟩⟩, ⟨.polynomial 42, [4], ⟨135, false, (715521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 1, 27, 18, 108, 32, 87], ⟨179, true, (64883/500000)⟩⟩]
def state13 : List Endpoint := [⟨179, true, (64883/500000)⟩, ⟨135, false, (715521/1000000)⟩, ⟨357, true, (168501/1000000)⟩, ⟨26, false, (155841/500000)⟩, ⟨578, true, (38777/125000)⟩, ⟨347, true, (74431/250000)⟩, ⟨345, true, (284479/1000000)⟩, ⟨256, true, (13777/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [82, 24, 28, 110, 115, 10, 37], ⟨237, true, (202463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [83, 25, 29, 111, 48, 108, 8], ⟨267, true, (138947/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [84, 26, 30, 112, 33, 10, 44], ⟨278, true, (32767/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, false⟩, [82, 90, 25, 14, 83, 81], ⟨16, false, (25773/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [83, 8, 22, 32, 83], ⟨57, false, (162963/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 0,2, true⟩, [1, 91, 55, 22, 89, 8], ⟨27, false, (13747/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [83, 109, 113, 36, 15, 12], ⟨456, true, (102301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [84, 110, 114, 37, 34, 33, 100], ⟨569, true, (68321/500000)⟩⟩]
def state14 : List Endpoint := [⟨569, true, (68321/500000)⟩, ⟨456, true, (102301/1000000)⟩, ⟨27, false, (13747/50000)⟩, ⟨57, false, (162963/500000)⟩, ⟨16, false, (25773/40000)⟩, ⟨278, true, (32767/125000)⟩, ⟨267, true, (138947/1000000)⟩, ⟨237, true, (202463/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨569, true, (68321/500000)⟩, ⟨456, true, (102301/1000000)⟩, ⟨27, false, (13747/50000)⟩, ⟨57, false, (162963/500000)⟩, ⟨278, true, (32767/125000)⟩, ⟨267, true, (138947/1000000)⟩, ⟨237, true, (202463/1000000)⟩, ⟨179, true, (64883/500000)⟩, ⟨135, false, (715521/1000000)⟩, ⟨357, true, (168501/1000000)⟩, ⟨578, true, (38777/125000)⟩, ⟨347, true, (74431/250000)⟩, ⟨345, true, (284479/1000000)⟩, ⟨256, true, (13777/40000)⟩, ⟨245, true, (103079/250000)⟩, ⟨367, true, (27931/250000)⟩, ⟨46, true, (23043/200000)⟩, ⟨247, true, (77383/500000)⟩, ⟨279, true, (14023/100000)⟩, ⟨17, true, (81523/500000)⟩, ⟨78, true, (7481/31250)⟩, ⟨37, true, (102427/500000)⟩, ⟨268, true, (186991/1000000)⟩, ⟨38, true, (11863/100000)⟩, ⟨359, true, (254327/1000000)⟩, ⟨235, true, (108841/250000)⟩, ⟨258, true, (724061/1000000)⟩, ⟨58, true, (177883/250000)⟩, ⟨27, true, (4159/40000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨267, false, (11103/50000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨15, false, (19791385893/31250000000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 20, 22, 23, 24, 25, 26, 27, 29, 31, 34, 45, 50, 51, 54, 55, 69, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [40, 61, 18, 6, 14, 12, 58], ⟨457, true, (168687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [41, 62, 19, 7, 14, 66, 1], ⟨567, true, (136123/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [40, 58, 24, 74, 30, 77, 22], ⟨67, true, (29027/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [40, 13, 7, 73, 40], ⟨278, false, (209347/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,1, false⟩, [41, 14, 8, 74, 75, 58], ⟨157, true, (177549/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [42, 15, 9, 75, 42], ⟨578, false, (233387/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 1, 69, 15, 86, 84, 83], ⟨27, true, (104059/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [41, 59, 69, 72, 15, 40], ⟨136, false, (541729/1000000)⟩⟩]
def state15 : List Endpoint := [⟨136, false, (541729/1000000)⟩, ⟨27, true, (104059/1000000)⟩, ⟨578, false, (233387/500000)⟩, ⟨157, true, (177549/1000000)⟩, ⟨278, false, (209347/500000)⟩, ⟨67, true, (29027/250000)⟩, ⟨567, true, (136123/1000000)⟩, ⟨457, true, (168687/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 59, 23, 71, 32, 61, 8], ⟨579, true, (128187/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 59, 61, 7, 85, 30, 32], ⟨36, true, (55853/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [4, 60, 62, 8, 13, 54], ⟨56, false, (591589/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [5, 61, 63, 9, 38, 31], ⟨68, true, (189461/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [6, 62, 64, 10, 37, 18, 85], ⟨236, true, (183021/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,8, false⟩, [7, 63, 65, 11, 39, 17], ⟨268, true, (196489/1000000)⟩⟩, ⟨.polynomial 43, [11, 64], ⟨58, true, (357979/500000)⟩⟩, ⟨.polynomial 0, [20, 65], ⟨258, true, (738797/1000000)⟩⟩]
def state16 : List Endpoint := [⟨258, true, (738797/1000000)⟩, ⟨58, true, (357979/500000)⟩, ⟨268, true, (196489/1000000)⟩, ⟨236, true, (183021/1000000)⟩, ⟨68, true, (189461/1000000)⟩, ⟨56, false, (591589/1000000)⟩, ⟨36, true, (55853/250000)⟩, ⟨579, true, (128187/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [6, 32, 84], ⟨34, true, (431627/1000000)⟩⟩, ⟨.polynomial 45, [33, 5, 73], ⟨48, true, (99419/250000)⟩⟩, ⟨.polynomial 46, [37, 15, 69], ⟨16, true, (186077/500000)⟩⟩, ⟨.polynomial 47, [6, 91, 87], ⟨234, true, (369021/1000000)⟩⟩, ⟨.polynomial 48, [26, 90, 29], ⟨235, true, (115991/250000)⟩⟩, ⟨.polynomial 49, [38, 91, 20], ⟨245, true, (416453/1000000)⟩⟩, ⟨.polynomial 60, [92, 27, 20], ⟨256, true, (36807/100000)⟩⟩, ⟨.polynomial 50, [60, 9, 75], ⟨256, false, (532421/1000000)⟩⟩]
def state17 : List Endpoint := [⟨256, false, (532421/1000000)⟩, ⟨256, true, (36807/100000)⟩, ⟨245, true, (416453/1000000)⟩, ⟨235, true, (115991/250000)⟩, ⟨234, true, (369021/1000000)⟩, ⟨16, true, (186077/500000)⟩, ⟨48, true, (99419/250000)⟩, ⟨34, true, (431627/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 2, [92, 89, 25], ⟨345, true, (288301/1000000)⟩⟩, ⟨.polynomial 51, [88, 86, 32], ⟨139, true, (157883/500000)⟩⟩, ⟨.polynomial 52, [24, 78, 76], ⟨578, true, (322123/1000000)⟩⟩, ⟨.polynomial 3, [107, 11, 105, 100, 68], ⟨28, true, (114133/1000000)⟩⟩, ⟨.polynomial 54, [6, 96, 100, 3, 70], ⟨456, true, (103469/1000000)⟩⟩, ⟨.polynomial 6, [107, 2, 14, 99, 66], ⟨57, true, (18851/125000)⟩⟩, ⟨.polynomial 7, [8, 83, 101, 88, 60], ⟨259, true, (237039/1000000)⟩⟩, ⟨.polynomial 61, [102, 4, 101, 85, 68], ⟨157, true, (36563/200000)⟩⟩]
def state18 : List Endpoint := [⟨157, true, (36563/200000)⟩, ⟨259, true, (237039/1000000)⟩, ⟨57, true, (18851/125000)⟩, ⟨456, true, (103469/1000000)⟩, ⟨28, true, (114133/1000000)⟩, ⟨578, true, (322123/1000000)⟩, ⟨139, true, (157883/500000)⟩, ⟨345, true, (288301/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 8, [7, 85, 98, 90, 62], ⟨359, true, (32069/125000)⟩⟩, ⟨.polynomial 55, [102, 86, 7, 93, 41], ⟨149, true, (30543/200000)⟩⟩, ⟨.polynomial 62, [51, 7, 104, 89, 30], ⟨457, true, (2263/12500)⟩⟩, ⟨.polynomial 12, [7, 99, 20, 108, 72], ⟨38, true, (59877/500000)⟩⟩, ⟨.polynomial 14, [21, 86, 56, 88, 30], ⟨68, true, (190343/1000000)⟩⟩, ⟨.polynomial 15, [21, 87, 41, 89, 31], ⟨268, true, (7977/40000)⟩⟩, ⟨.polynomial 63, [109, 35, 6, 67, 108, 19, 27], ⟨127, true, (42399/250000)⟩⟩, ⟨.polynomial 18, [22, 109, 50, 117, 114, 18, 78], ⟨37, true, (214153/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (214153/1000000)⟩, ⟨127, true, (42399/250000)⟩, ⟨268, true, (7977/40000)⟩, ⟨68, true, (190343/1000000)⟩, ⟨38, true, (59877/500000)⟩, ⟨457, true, (2263/12500)⟩, ⟨149, true, (30543/200000)⟩, ⟨359, true, (32069/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨37, true, (214153/1000000)⟩, ⟨127, true, (42399/250000)⟩, ⟨268, true, (7977/40000)⟩, ⟨68, true, (190343/1000000)⟩, ⟨38, true, (59877/500000)⟩, ⟨457, true, (2263/12500)⟩, ⟨149, true, (30543/200000)⟩, ⟨359, true, (32069/125000)⟩, ⟨157, true, (36563/200000)⟩, ⟨259, true, (237039/1000000)⟩, ⟨57, true, (18851/125000)⟩, ⟨456, true, (103469/1000000)⟩, ⟨28, true, (114133/1000000)⟩, ⟨578, true, (322123/1000000)⟩, ⟨139, true, (157883/500000)⟩, ⟨256, false, (532421/1000000)⟩, ⟨256, true, (36807/100000)⟩, ⟨235, true, (115991/250000)⟩, ⟨234, true, (369021/1000000)⟩, ⟨16, true, (186077/500000)⟩, ⟨48, true, (99419/250000)⟩, ⟨258, true, (738797/1000000)⟩, ⟨58, true, (357979/500000)⟩, ⟨236, true, (183021/1000000)⟩, ⟨579, true, (128187/1000000)⟩, ⟨27, true, (104059/1000000)⟩, ⟨67, true, (29027/250000)⟩, ⟨567, true, (136123/1000000)⟩, ⟨27, false, (13747/50000)⟩, ⟨278, true, (32767/125000)⟩, ⟨267, true, (138947/1000000)⟩, ⟨237, true, (202463/1000000)⟩, ⟨247, true, (77383/500000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨267, false, (11103/50000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨15, false, (19791385893/31250000000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 24, 25, 27, 31, 33, 37, 38, 42, 44, 45, 46, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [79, 21, 59, 82, 20, 74, 43], ⟨78, true, (244109/1000000)⟩⟩, ⟨.polynomial 56, [20, 75, 56, 83, 27, 76, 16], ⟨17, true, (8769/50000)⟩⟩, ⟨.polynomial 57, [59, 34, 8, 76, 64, 3, 36], ⟨279, true, (144993/1000000)⟩⟩, ⟨.polynomial 64, [27, 80, 68, 24, 10, 32, 43], ⟨357, true, (16891/100000)⟩⟩, ⟨.polynomial 23, [86, 63, 25, 83, 16, 9, 52], ⟨247, true, (79413/500000)⟩⟩, ⟨.polynomial 58, [88, 61, 81, 27, 38, 68, 46], ⟨46, true, (28929/250000)⟩⟩, ⟨.polynomial 65, [23, 60, 74, 36, 83, 33, 47], ⟨367, true, (57533/500000)⟩⟩, ⟨.polynomial 29, [17, 33, 34], ⟨56, true, (403039/1000000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (403039/1000000)⟩, ⟨367, true, (57533/500000)⟩, ⟨46, true, (28929/250000)⟩, ⟨247, true, (79413/500000)⟩, ⟨357, true, (16891/100000)⟩, ⟨279, true, (144993/1000000)⟩, ⟨17, true, (8769/50000)⟩, ⟨78, true, (244109/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 66, [56, 7, 21], ⟨57, false, (154651/500000)⟩⟩, ⟨.polynomial 66, [19, 8, 22], ⟨58, true, (8963/12500)⟩⟩, ⟨.polynomial 67, [41, 84, 6], ⟨235, true, (464373/1000000)⟩⟩, ⟨.polynomial 32, [6, 85, 16], ⟨245, true, (216433/500000)⟩⟩, ⟨.polynomial 33, [88, 14, 72], ⟨248, true, (15417/40000)⟩⟩, ⟨.polynomial 68, [87, 54, 26], ⟨278, false, (406787/1000000)⟩⟩, ⟨.polynomial 59, [86, 83, 25], ⟨345, true, (289469/1000000)⟩⟩, ⟨.polynomial 35, [87, 8, 76], ⟨347, true, (150533/500000)⟩⟩]
def state21 : List Endpoint := [⟨347, true, (150533/500000)⟩, ⟨345, true, (289469/1000000)⟩, ⟨278, false, (406787/1000000)⟩, ⟨248, true, (15417/40000)⟩, ⟨245, true, (216433/500000)⟩, ⟨235, true, (464373/1000000)⟩, ⟨58, true, (8963/12500)⟩, ⟨57, false, (154651/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [52, 44], ⟨26, false, (75919/250000)⟩⟩, ⟨.polynomial 40, [1, 56], ⟨357, true, (21299/125000)⟩⟩, ⟨.polynomial 42, [3], ⟨135, false, (710531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 1, 29, 19, 97, 33, 76], ⟨179, true, (65837/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [71, 25, 30, 99, 104, 38, 9], ⟨237, true, (106327/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [72, 26, 31, 100, 54, 97, 37], ⟨267, true, (5733/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [73, 27, 32, 101, 34, 9, 43], ⟨278, true, (134837/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, false⟩, [71, 79, 26, 15, 72, 70], ⟨16, false, (160731/250000)⟩⟩]
def state22 : List Endpoint := [⟨16, false, (160731/250000)⟩, ⟨278, true, (134837/500000)⟩, ⟨267, true, (5733/40000)⟩, ⟨237, true, (106327/500000)⟩, ⟨179, true, (65837/500000)⟩, ⟨135, false, (710531/1000000)⟩, ⟨357, true, (21299/125000)⟩, ⟨26, false, (75919/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 0,2, true⟩, [0, 79, 50, 22, 77, 7], ⟨27, false, (4256/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [71, 97, 101, 48, 13, 10], ⟨456, true, (2121/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [72, 98, 102, 49, 35, 33, 88], ⟨569, true, (138159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [71, 92, 24, 6, 43, 96, 0], ⟨567, true, (70047/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [70, 88, 30, 104, 53, 107, 27], ⟨67, true, (116813/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [70, 42, 6, 103, 111, 19], ⟨57, true, (150931/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [71, 43, 7, 104, 71], ⟨578, false, (114809/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 39, 98, 13, 115, 113, 112], ⟨27, true, (104137/1000000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (104137/1000000)⟩, ⟨578, false, (114809/250000)⟩, ⟨57, true, (150931/1000000)⟩, ⟨67, true, (116813/1000000)⟩, ⟨567, true, (70047/500000)⟩, ⟨569, true, (138159/1000000)⟩, ⟨456, true, (2121/20000)⟩, ⟨27, false, (4256/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨27, true, (104137/1000000)⟩, ⟨578, false, (114809/250000)⟩, ⟨57, true, (150931/1000000)⟩, ⟨67, true, (116813/1000000)⟩, ⟨567, true, (70047/500000)⟩, ⟨569, true, (138159/1000000)⟩, ⟨456, true, (2121/20000)⟩, ⟨27, false, (4256/15625)⟩, ⟨278, true, (134837/500000)⟩, ⟨267, true, (5733/40000)⟩, ⟨237, true, (106327/500000)⟩, ⟨179, true, (65837/500000)⟩, ⟨135, false, (710531/1000000)⟩, ⟨357, true, (21299/125000)⟩, ⟨347, true, (150533/500000)⟩, ⟨278, false, (406787/1000000)⟩, ⟨245, true, (216433/500000)⟩, ⟨235, true, (464373/1000000)⟩, ⟨58, true, (8963/12500)⟩, ⟨57, false, (154651/500000)⟩, ⟨367, true, (57533/500000)⟩, ⟨46, true, (28929/250000)⟩, ⟨247, true, (79413/500000)⟩, ⟨17, true, (8769/50000)⟩, ⟨78, true, (244109/1000000)⟩, ⟨37, true, (214153/1000000)⟩, ⟨38, true, (59877/500000)⟩, ⟨457, true, (2263/12500)⟩, ⟨359, true, (32069/125000)⟩, ⟨578, true, (322123/1000000)⟩, ⟨258, true, (738797/1000000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨267, false, (11103/50000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23, 25, 26, 27, 30, 31, 32, 36, 37, 39, 45, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [36, 53, 62, 65, 12, 35], ⟨136, false, (538843/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 53, 21, 64, 29, 55, 6], ⟨579, true, (129021/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 53, 55, 6, 78, 27, 28], ⟨36, true, (56921/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [4, 54, 56, 7, 22, 49], ⟨56, false, (291781/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [5, 55, 57, 8, 22, 28], ⟨68, true, (97321/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [6, 56, 58, 9, 22, 15, 78], ⟨236, true, (96219/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,8, false⟩, [7, 57, 59, 10, 36, 14], ⟨268, true, (8169/40000)⟩⟩, ⟨.polynomial 0, [16, 58], ⟨258, true, (29727/40000)⟩⟩]
def state24 : List Endpoint := [⟨258, true, (29727/40000)⟩, ⟨268, true, (8169/40000)⟩, ⟨236, true, (96219/500000)⟩, ⟨68, true, (97321/500000)⟩, ⟨56, false, (291781/500000)⟩, ⟨36, true, (56921/250000)⟩, ⟨579, true, (129021/1000000)⟩, ⟨136, false, (538843/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [5, 29, 76], ⟨34, true, (1091/2500)⟩⟩, ⟨.polynomial 69, [84, 11, 36], ⟨45, true, (424971/1000000)⟩⟩, ⟨.polynomial 45, [31, 5, 67], ⟨48, true, (201679/500000)⟩⟩, ⟨.polynomial 1, [13, 35, 40], ⟨58, true, (717163/1000000)⟩⟩, ⟨.polynomial 46, [35, 15, 64], ⟨16, true, (385193/1000000)⟩⟩, ⟨.polynomial 47, [7, 85, 81], ⟨234, true, (189219/500000)⟩⟩, ⟨.polynomial 48, [24, 84, 27], ⟨235, true, (238023/500000)⟩⟩, ⟨.polynomial 60, [85, 24, 19], ⟨256, true, (376419/1000000)⟩⟩]
def state25 : List Endpoint := [⟨256, true, (376419/1000000)⟩, ⟨235, true, (238023/500000)⟩, ⟨234, true, (189219/500000)⟩, ⟨16, true, (385193/1000000)⟩, ⟨58, true, (717163/1000000)⟩, ⟨48, true, (201679/500000)⟩, ⟨45, true, (424971/1000000)⟩, ⟨34, true, (1091/2500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 50, [55, 9, 69], ⟨256, false, (104937/200000)⟩⟩, ⟨.polynomial 2, [85, 82, 23], ⟨345, true, (5841/20000)⟩⟩, ⟨.polynomial 51, [81, 79, 29], ⟨139, true, (158837/500000)⟩⟩, ⟨.polynomial 52, [23, 72, 70], ⟨578, true, (163047/500000)⟩⟩, ⟨.polynomial 3, [99, 12, 98, 93, 63], ⟨28, true, (57339/500000)⟩⟩, ⟨.polynomial 54, [37, 89, 93, 3, 65], ⟨456, true, (106429/1000000)⟩⟩, ⟨.polynomial 6, [100, 2, 10, 92, 61], ⟨57, true, (30361/200000)⟩⟩, ⟨.polynomial 7, [39, 77, 94, 82, 55], ⟨259, true, (242027/1000000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (242027/1000000)⟩, ⟨57, true, (30361/200000)⟩, ⟨456, true, (106429/1000000)⟩, ⟨28, true, (57339/500000)⟩, ⟨578, true, (163047/500000)⟩, ⟨139, true, (158837/500000)⟩, ⟨345, true, (5841/20000)⟩, ⟨256, false, (104937/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 61, [95, 4, 94, 79, 63], ⟨157, true, (184571/1000000)⟩⟩, ⟨.polynomial 8, [7, 79, 91, 84, 57], ⟨359, true, (257691/1000000)⟩⟩, ⟨.polynomial 55, [95, 80, 7, 86, 38], ⟨149, true, (19271/125000)⟩⟩, ⟨.polynomial 62, [49, 7, 97, 83, 42], ⟨457, true, (38221/200000)⟩⟩, ⟨.polynomial 12, [7, 92, 16, 101, 67], ⟨38, true, (4803/40000)⟩⟩, ⟨.polynomial 14, [17, 80, 53, 82, 30], ⟨68, true, (194667/1000000)⟩⟩, ⟨.polynomial 15, [22, 81, 38, 83, 31], ⟨268, true, (25639/125000)⟩⟩, ⟨.polynomial 63, [102, 34, 6, 62, 101, 18, 27], ⟨127, true, (174833/1000000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (174833/1000000)⟩, ⟨268, true, (25639/125000)⟩, ⟨68, true, (194667/1000000)⟩, ⟨38, true, (4803/40000)⟩, ⟨457, true, (38221/200000)⟩, ⟨149, true, (19271/125000)⟩, ⟨359, true, (257691/1000000)⟩, ⟨157, true, (184571/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 18, [23, 102, 46, 110, 107, 17, 73], ⟨37, true, (4351/20000)⟩⟩, ⟨.polynomial 20, [108, 25, 89, 111, 22, 103, 74], ⟨78, true, (122789/500000)⟩⟩, ⟨.polynomial 56, [21, 104, 86, 112, 37, 105, 17], ⟨17, true, (36153/200000)⟩⟩, ⟨.polynomial 57, [89, 57, 8, 105, 94, 3, 67], ⟨279, true, (148261/1000000)⟩⟩, ⟨.polynomial 64, [34, 109, 97, 28, 10, 44, 74], ⟨357, true, (172023/1000000)⟩⟩, ⟨.polynomial 22, [115, 94, 25, 109, 16, 15, 76], ⟨46, true, (29037/250000)⟩⟩, ⟨.polynomial 23, [116, 94, 30, 113, 17, 10, 84], ⟨247, true, (80361/500000)⟩⟩, ⟨.polynomial 65, [24, 90, 103, 48, 112, 43, 78], ⟨367, true, (118369/1000000)⟩⟩]
def state28 : List Endpoint := [⟨367, true, (118369/1000000)⟩, ⟨247, true, (80361/500000)⟩, ⟨46, true, (29037/250000)⟩, ⟨357, true, (172023/1000000)⟩, ⟨279, true, (148261/1000000)⟩, ⟨17, true, (36153/200000)⟩, ⟨78, true, (122789/500000)⟩, ⟨37, true, (4351/20000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨367, true, (118369/1000000)⟩, ⟨247, true, (80361/500000)⟩, ⟨46, true, (29037/250000)⟩, ⟨357, true, (172023/1000000)⟩, ⟨279, true, (148261/1000000)⟩, ⟨17, true, (36153/200000)⟩, ⟨78, true, (122789/500000)⟩, ⟨37, true, (4351/20000)⟩, ⟨268, true, (25639/125000)⟩, ⟨68, true, (194667/1000000)⟩, ⟨38, true, (4803/40000)⟩, ⟨457, true, (38221/200000)⟩, ⟨359, true, (257691/1000000)⟩, ⟨157, true, (184571/1000000)⟩, ⟨259, true, (242027/1000000)⟩, ⟨57, true, (30361/200000)⟩, ⟨456, true, (106429/1000000)⟩, ⟨28, true, (57339/500000)⟩, ⟨578, true, (163047/500000)⟩, ⟨139, true, (158837/500000)⟩, ⟨256, true, (376419/1000000)⟩, ⟨234, true, (189219/500000)⟩, ⟨45, true, (424971/1000000)⟩, ⟨258, true, (29727/40000)⟩, ⟨236, true, (96219/500000)⟩, ⟨27, true, (104137/1000000)⟩, ⟨67, true, (116813/1000000)⟩, ⟨567, true, (70047/500000)⟩, ⟨27, false, (4256/15625)⟩, ⟨237, true, (106327/500000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨267, false, (11103/50000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 30, 32, 34, 40, 43, 44, 47, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 70, [22, 46, 31], ⟨15, false, (125601/200000)⟩⟩, ⟨.polynomial 29, [16, 27, 28], ⟨56, true, (51089/125000)⟩⟩, ⟨.polynomial 66, [47, 8, 20], ⟨57, false, (151931/500000)⟩⟩, ⟨.polynomial 66, [18, 9, 21], ⟨58, true, (723477/1000000)⟩⟩, ⟨.polynomial 67, [33, 73, 7], ⟨235, true, (477677/1000000)⟩⟩, ⟨.polynomial 32, [6, 74, 16], ⟨245, true, (444827/1000000)⟩⟩, ⟨.polynomial 33, [77, 14, 62], ⟨248, true, (48889/125000)⟩⟩, ⟨.polynomial 68, [76, 45, 25], ⟨278, false, (6294/15625)⟩⟩]
def state29 : List Endpoint := [⟨278, false, (6294/15625)⟩, ⟨248, true, (48889/125000)⟩, ⟨245, true, (444827/1000000)⟩, ⟨235, true, (477677/1000000)⟩, ⟨58, true, (723477/1000000)⟩, ⟨57, false, (151931/500000)⟩, ⟨56, true, (51089/125000)⟩, ⟨15, false, (125601/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [75, 72, 24], ⟨345, true, (292429/1000000)⟩⟩, ⟨.polynomial 35, [76, 9, 66], ⟨347, true, (304369/1000000)⟩⟩, ⟨.polynomial 38, [43, 38], ⟨26, false, (151321/500000)⟩⟩, ⟨.polynomial 40, [1, 47], ⟨357, true, (172261/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨135, false, (707571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 1, 28, 20, 86, 32, 66], ⟨179, true, (132263/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [61, 25, 29, 88, 92, 35, 9], ⟨237, true, (54319/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [62, 26, 30, 89, 45, 86, 35], ⟨267, true, (145109/1000000)⟩⟩]
def state30 : List Endpoint := [⟨267, true, (145109/1000000)⟩, ⟨237, true, (54319/250000)⟩, ⟨179, true, (132263/1000000)⟩, ⟨135, false, (707571/1000000)⟩, ⟨357, true, (172261/1000000)⟩, ⟨26, false, (151321/500000)⟩, ⟨347, true, (304369/1000000)⟩, ⟨345, true, (292429/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [63, 27, 31, 90, 33, 9, 39], ⟨278, true, (27243/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, false⟩, [62, 69, 26, 15, 16, 61], ⟨16, false, (32059/50000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 0,2, true⟩, [0, 69, 44, 23, 67, 7], ⟨27, false, (135883/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [62, 86, 90, 43, 13, 10], ⟨456, true, (108241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [63, 87, 91, 44, 34, 32, 78], ⟨569, true, (139059/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [62, 81, 25, 6, 41, 85, 0], ⟨567, true, (70837/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 78, 30, 93, 47, 96, 28], ⟨67, true, (1463/12500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [61, 41, 6, 92, 100, 19], ⟨57, true, (3813/25000)⟩⟩]
def state31 : List Endpoint := [⟨57, true, (3813/25000)⟩, ⟨67, true, (1463/12500)⟩, ⟨567, true, (70837/500000)⟩, ⟨569, true, (139059/1000000)⟩, ⟨456, true, (108241/1000000)⟩, ⟨27, false, (135883/500000)⟩, ⟨16, false, (32059/50000)⟩, ⟨278, true, (27243/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [62, 42, 7, 93, 62], ⟨578, false, (2853/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 38, 87, 13, 103, 102, 101], ⟨27, true, (104183/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [61, 78, 87, 90, 13, 60], ⟨136, false, (53713/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 78, 27, 89, 39, 80, 6], ⟨579, true, (129489/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 78, 80, 6, 103, 35, 38], ⟨36, true, (114609/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [4, 79, 81, 7, 26, 74], ⟨56, false, (580691/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [5, 80, 82, 8, 26, 36], ⟨68, true, (49357/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [6, 81, 83, 9, 26, 16, 103], ⟨236, true, (19669/100000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (19669/100000)⟩, ⟨68, true, (49357/250000)⟩, ⟨56, false, (580691/1000000)⟩, ⟨36, true, (114609/500000)⟩, ⟨579, true, (129489/1000000)⟩, ⟨136, false, (53713/100000)⟩, ⟨27, true, (104183/1000000)⟩, ⟨578, false, (2853/6250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨236, true, (19669/100000)⟩, ⟨68, true, (49357/250000)⟩, ⟨56, false, (580691/1000000)⟩, ⟨36, true, (114609/500000)⟩, ⟨579, true, (129489/1000000)⟩, ⟨27, true, (104183/1000000)⟩, ⟨578, false, (2853/6250)⟩, ⟨57, true, (3813/25000)⟩, ⟨67, true, (1463/12500)⟩, ⟨567, true, (70837/500000)⟩, ⟨456, true, (108241/1000000)⟩, ⟨27, false, (135883/500000)⟩, ⟨278, true, (27243/100000)⟩, ⟨267, true, (145109/1000000)⟩, ⟨237, true, (54319/250000)⟩, ⟨179, true, (132263/1000000)⟩, ⟨135, false, (707571/1000000)⟩, ⟨357, true, (172261/1000000)⟩, ⟨347, true, (304369/1000000)⟩, ⟨278, false, (6294/15625)⟩, ⟨245, true, (444827/1000000)⟩, ⟨247, true, (80361/500000)⟩, ⟨46, true, (29037/250000)⟩, ⟨17, true, (36153/200000)⟩, ⟨78, true, (122789/500000)⟩, ⟨457, true, (38221/200000)⟩, ⟨578, true, (163047/500000)⟩, ⟨258, true, (29727/40000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 26, 33, 34, 37, 38, 43, 50, 55, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,7, false⟩, [6, 46, 48, 9, 65, 19], ⟨267, false, (27467/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,8, false⟩, [7, 47, 49, 10, 28, 13], ⟨268, true, (3233/15625)⟩⟩, ⟨.polynomial 0, [15, 48], ⟨258, true, (744959/1000000)⟩⟩, ⟨.polynomial 44, [6, 25, 66], ⟨34, true, (219183/500000)⟩⟩, ⟨.polynomial 69, [74, 11, 29], ⟨45, true, (3493/8000)⟩⟩, ⟨.polynomial 45, [27, 6, 57], ⟨48, true, (25411/62500)⟩⟩, ⟨.polynomial 1, [13, 30, 32], ⟨58, true, (22631/31250)⟩⟩, ⟨.polynomial 46, [30, 15, 54], ⟨16, true, (78161/200000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (78161/200000)⟩, ⟨58, true, (22631/31250)⟩, ⟨48, true, (25411/62500)⟩, ⟨45, true, (3493/8000)⟩, ⟨34, true, (219183/500000)⟩, ⟨258, true, (744959/1000000)⟩, ⟨268, true, (3233/15625)⟩, ⟨267, false, (27467/125000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [8, 75, 71], ⟨234, true, (38269/100000)⟩⟩, ⟨.polynomial 48, [23, 74, 26], ⟨235, true, (482537/1000000)⟩⟩, ⟨.polynomial 60, [75, 23, 19], ⟨256, true, (379783/1000000)⟩⟩, ⟨.polynomial 50, [45, 9, 59], ⟨256, false, (260999/500000)⟩⟩, ⟨.polynomial 2, [75, 72, 22], ⟨345, true, (294241/1000000)⟩⟩, ⟨.polynomial 51, [71, 69, 28], ⟨139, true, (318263/1000000)⟩⟩, ⟨.polynomial 52, [23, 62, 60], ⟨578, true, (163837/500000)⟩⟩, ⟨.polynomial 3, [89, 12, 88, 83, 53], ⟨28, true, (1149/10000)⟩⟩]
def state34 : List Endpoint := [⟨28, true, (1149/10000)⟩, ⟨578, true, (163837/500000)⟩, ⟨139, true, (318263/1000000)⟩, ⟨345, true, (294241/1000000)⟩, ⟨256, false, (260999/500000)⟩, ⟨256, true, (379783/1000000)⟩, ⟨235, true, (482537/1000000)⟩, ⟨234, true, (38269/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [36, 79, 83, 3, 55], ⟨456, true, (108507/1000000)⟩⟩, ⟨.polynomial 6, [90, 2, 10, 82, 51], ⟨57, true, (152943/1000000)⟩⟩, ⟨.polynomial 7, [38, 67, 84, 72, 47], ⟨259, true, (245663/1000000)⟩⟩, ⟨.polynomial 61, [85, 4, 84, 69, 53], ⟨157, true, (18527/100000)⟩⟩, ⟨.polynomial 8, [7, 69, 81, 74, 49], ⟨359, true, (258357/1000000)⟩⟩, ⟨.polynomial 55, [85, 70, 7, 76, 37], ⟨149, true, (154931/1000000)⟩⟩, ⟨.polynomial 62, [43, 7, 87, 73, 41], ⟨457, true, (97577/500000)⟩⟩, ⟨.polynomial 12, [7, 82, 16, 91, 57], ⟨38, true, (60473/500000)⟩⟩]
def state35 : List Endpoint := [⟨38, true, (60473/500000)⟩, ⟨457, true, (97577/500000)⟩, ⟨149, true, (154931/1000000)⟩, ⟨359, true, (258357/1000000)⟩, ⟨157, true, (18527/100000)⟩, ⟨259, true, (245663/1000000)⟩, ⟨57, true, (152943/1000000)⟩, ⟨456, true, (108507/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [17, 70, 48, 72, 30], ⟨68, true, (98787/500000)⟩⟩, ⟨.polynomial 15, [22, 71, 37, 73, 31], ⟨268, true, (8291/40000)⟩⟩, ⟨.polynomial 63, [92, 34, 6, 54, 91, 18, 28], ⟨127, true, (176893/1000000)⟩⟩, ⟨.polynomial 18, [23, 92, 45, 100, 97, 17, 63], ⟨37, true, (21971/100000)⟩⟩, ⟨.polynomial 20, [98, 25, 79, 101, 22, 93, 64], ⟨78, true, (246309/1000000)⟩⟩, ⟨.polynomial 56, [21, 94, 76, 102, 37, 95, 17], ⟨17, true, (91427/500000)⟩⟩, ⟨.polynomial 57, [79, 51, 8, 95, 84, 3, 59], ⟨279, true, (29939/200000)⟩⟩, ⟨.polynomial 64, [35, 99, 87, 28, 10, 43, 64], ⟨357, true, (173281/1000000)⟩⟩]
def state36 : List Endpoint := [⟨357, true, (173281/1000000)⟩, ⟨279, true, (29939/200000)⟩, ⟨17, true, (91427/500000)⟩, ⟨78, true, (246309/1000000)⟩, ⟨37, true, (21971/100000)⟩, ⟨127, true, (176893/1000000)⟩, ⟨268, true, (8291/40000)⟩, ⟨68, true, (98787/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 22, [105, 84, 25, 99, 16, 15, 66], ⟨46, true, (117263/1000000)⟩⟩, ⟨.polynomial 23, [106, 84, 30, 103, 17, 10, 74], ⟨247, true, (161491/1000000)⟩⟩, ⟨.polynomial 65, [24, 80, 93, 47, 102, 43, 68], ⟨367, true, (119887/1000000)⟩⟩, ⟨.polynomial 70, [30, 77, 64], ⟨15, false, (616351/1000000)⟩⟩, ⟨.polynomial 29, [18, 44, 45], ⟨56, true, (411657/1000000)⟩⟩, ⟨.polynomial 66, [78, 8, 22], ⟨57, false, (301551/1000000)⟩⟩, ⟨.polynomial 66, [20, 9, 23], ⟨58, true, (363463/500000)⟩⟩, ⟨.polynomial 67, [53, 104, 7], ⟨235, true, (483557/1000000)⟩⟩]
def state37 : List Endpoint := [⟨235, true, (483557/1000000)⟩, ⟨58, true, (363463/500000)⟩, ⟨57, false, (301551/1000000)⟩, ⟨56, true, (411657/1000000)⟩, ⟨15, false, (616351/1000000)⟩, ⟨367, true, (119887/1000000)⟩, ⟨247, true, (161491/1000000)⟩, ⟨46, true, (117263/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨235, true, (483557/1000000)⟩, ⟨58, true, (363463/500000)⟩, ⟨57, false, (301551/1000000)⟩, ⟨56, true, (411657/1000000)⟩, ⟨15, false, (616351/1000000)⟩, ⟨367, true, (119887/1000000)⟩, ⟨247, true, (161491/1000000)⟩, ⟨46, true, (117263/1000000)⟩, ⟨357, true, (173281/1000000)⟩, ⟨279, true, (29939/200000)⟩, ⟨17, true, (91427/500000)⟩, ⟨78, true, (246309/1000000)⟩, ⟨37, true, (21971/100000)⟩, ⟨268, true, (8291/40000)⟩, ⟨68, true, (98787/500000)⟩, ⟨38, true, (60473/500000)⟩, ⟨457, true, (97577/500000)⟩, ⟨359, true, (258357/1000000)⟩, ⟨157, true, (18527/100000)⟩, ⟨259, true, (245663/1000000)⟩, ⟨57, true, (152943/1000000)⟩, ⟨456, true, (108507/1000000)⟩, ⟨28, true, (1149/10000)⟩, ⟨578, true, (163837/500000)⟩, ⟨139, true, (318263/1000000)⟩, ⟨256, true, (379783/1000000)⟩, ⟨234, true, (38269/100000)⟩, ⟨258, true, (744959/1000000)⟩, ⟨267, false, (27467/125000)⟩, ⟨236, true, (19669/100000)⟩, ⟨27, true, (104183/1000000)⟩, ⟨67, true, (1463/12500)⟩, ⟨27, false, (135883/500000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 37, 39, 40, 45, 48, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [6, 70, 16], ⟨245, true, (89929/200000)⟩⟩, ⟨.polynomial 33, [73, 14, 58], ⟨248, true, (15731/40000)⟩⟩, ⟨.polynomial 68, [72, 41, 25], ⟨278, false, (100309/250000)⟩⟩, ⟨.polynomial 59, [71, 68, 24], ⟨345, true, (294507/1000000)⟩⟩, ⟨.polynomial 35, [72, 9, 62], ⟨347, true, (305887/1000000)⟩⟩, ⟨.polynomial 38, [33, 37], ⟨26, false, (74807/250000)⟩⟩, ⟨.polynomial 42, [2], ⟨135, false, (705493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 15, 27, 19, 81, 31, 61], ⟨179, true, (132661/1000000)⟩⟩]
def state38 : List Endpoint := [⟨179, true, (132661/1000000)⟩, ⟨135, false, (705493/1000000)⟩, ⟨26, false, (74807/250000)⟩, ⟨347, true, (305887/1000000)⟩, ⟨345, true, (294507/1000000)⟩, ⟨278, false, (100309/250000)⟩, ⟨248, true, (15731/40000)⟩, ⟨245, true, (89929/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [56, 24, 28, 83, 87, 34, 8], ⟨237, true, (219667/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [57, 25, 29, 84, 42, 81, 34], ⟨267, true, (145827/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [58, 26, 30, 85, 32, 8, 37], ⟨278, true, (273841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, false⟩, [57, 64, 25, 14, 15, 56], ⟨16, false, (127631/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 0,2, true⟩, [0, 64, 43, 22, 62, 6], ⟨27, false, (13523/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [57, 81, 85, 42, 12, 9], ⟨456, true, (54627/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [58, 82, 86, 43, 33, 31, 73], ⟨569, true, (13969/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [57, 76, 24, 6, 40, 80, 0], ⟨567, true, (71213/500000)⟩⟩]
def state39 : List Endpoint := [⟨567, true, (71213/500000)⟩, ⟨569, true, (13969/100000)⟩, ⟨456, true, (54627/500000)⟩, ⟨27, false, (13523/50000)⟩, ⟨16, false, (127631/200000)⟩, ⟨278, true, (273841/1000000)⟩, ⟨267, true, (145827/1000000)⟩, ⟨237, true, (219667/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [56, 73, 29, 88, 46, 91, 27], ⟨67, true, (58577/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [56, 40, 6, 87, 95, 18], ⟨57, true, (38313/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [57, 41, 7, 88, 57], ⟨578, false, (455069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 37, 82, 27, 98, 97, 96], ⟨27, true, (13027/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [57, 73, 82, 85, 13, 56], ⟨136, false, (66991/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 73, 26, 84, 38, 75, 6], ⟨579, true, (32449/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 73, 75, 6, 98, 34, 37], ⟨36, true, (230513/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [4, 74, 76, 7, 25, 69], ⟨56, false, (115861/200000)⟩⟩]
def state40 : List Endpoint := [⟨56, false, (115861/200000)⟩, ⟨36, true, (230513/1000000)⟩, ⟨579, true, (32449/250000)⟩, ⟨136, false, (66991/125000)⟩, ⟨27, true, (13027/125000)⟩, ⟨578, false, (455069/1000000)⟩, ⟨57, true, (38313/250000)⟩, ⟨67, true, (58577/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [5, 75, 77, 8, 25, 35], ⟨68, true, (99447/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [6, 76, 78, 9, 25, 16, 98], ⟨236, true, (99351/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,7, false⟩, [7, 77, 79, 10, 96, 23], ⟨267, false, (109117/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,8, false⟩, [8, 78, 80, 11, 54, 16], ⟨268, true, (104103/500000)⟩⟩, ⟨.polynomial 0, [18, 79], ⟨258, true, (745677/1000000)⟩⟩, ⟨.polynomial 44, [6, 36, 97], ⟨34, true, (55097/125000)⟩⟩, ⟨.polynomial 69, [105, 12, 46], ⟨45, true, (220703/500000)⟩⟩, ⟨.polynomial 45, [38, 6, 88], ⟨48, true, (409157/1000000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (409157/1000000)⟩, ⟨45, true, (220703/500000)⟩, ⟨34, true, (55097/125000)⟩, ⟨258, true, (745677/1000000)⟩, ⟨268, true, (104103/500000)⟩, ⟨267, false, (109117/500000)⟩, ⟨236, true, (99351/500000)⟩, ⟨68, true, (99447/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨48, true, (409157/1000000)⟩, ⟨45, true, (220703/500000)⟩, ⟨34, true, (55097/125000)⟩, ⟨258, true, (745677/1000000)⟩, ⟨268, true, (104103/500000)⟩, ⟨267, false, (109117/500000)⟩, ⟨236, true, (99351/500000)⟩, ⟨56, false, (115861/200000)⟩, ⟨579, true, (32449/250000)⟩, ⟨27, true, (13027/125000)⟩, ⟨578, false, (455069/1000000)⟩, ⟨57, true, (38313/250000)⟩, ⟨67, true, (58577/500000)⟩, ⟨567, true, (71213/500000)⟩, ⟨456, true, (54627/500000)⟩, ⟨27, false, (13523/50000)⟩, ⟨278, true, (273841/1000000)⟩, ⟨267, true, (145827/1000000)⟩, ⟨237, true, (219667/1000000)⟩, ⟨179, true, (132661/1000000)⟩, ⟨135, false, (705493/1000000)⟩, ⟨347, true, (305887/1000000)⟩, ⟨278, false, (100309/250000)⟩, ⟨245, true, (89929/200000)⟩, ⟨247, true, (161491/1000000)⟩, ⟨357, true, (173281/1000000)⟩, ⟨17, true, (91427/500000)⟩, ⟨78, true, (246309/1000000)⟩, ⟨578, true, (163837/500000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 27, 29, 31, 38, 40, 42, 43, 55, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 1, [11, 27, 28], ⟨58, true, (145447/200000)⟩⟩, ⟨.polynomial 46, [27, 13, 49], ⟨16, true, (24563/62500)⟩⟩, ⟨.polynomial 47, [8, 70, 66], ⟨234, true, (192351/500000)⟩⟩, ⟨.polynomial 48, [21, 69, 28], ⟨235, true, (121487/250000)⟩⟩, ⟨.polynomial 60, [70, 21, 17], ⟨256, true, (381253/1000000)⟩⟩, ⟨.polynomial 50, [40, 9, 54], ⟨256, false, (8136/15625)⟩⟩, ⟨.polynomial 2, [70, 67, 20], ⟨345, true, (147627/500000)⟩⟩, ⟨.polynomial 51, [66, 64, 26], ⟨139, true, (318661/1000000)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (318661/1000000)⟩, ⟨345, true, (147627/500000)⟩, ⟨256, false, (8136/15625)⟩, ⟨256, true, (381253/1000000)⟩, ⟨235, true, (121487/250000)⟩, ⟨234, true, (192351/500000)⟩, ⟨16, true, (24563/62500)⟩, ⟨58, true, (145447/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 52, [21, 57, 55], ⟨578, true, (164213/500000)⟩⟩, ⟨.polynomial 3, [84, 12, 83, 78, 48], ⟨28, true, (114989/1000000)⟩⟩, ⟨.polynomial 54, [33, 74, 78, 3, 50], ⟨456, true, (109363/1000000)⟩⟩, ⟨.polynomial 6, [85, 2, 10, 77, 46], ⟨57, true, (3069/20000)⟩⟩, ⟨.polynomial 7, [35, 62, 79, 67, 42], ⟨259, true, (247127/1000000)⟩⟩, ⟨.polynomial 61, [80, 4, 79, 64, 48], ⟨157, true, (92801/500000)⟩⟩, ⟨.polynomial 8, [7, 64, 76, 69, 44], ⟨359, true, (51733/200000)⟩⟩, ⟨.polynomial 55, [80, 65, 7, 71, 35], ⟨149, true, (155467/1000000)⟩⟩]
def state43 : List Endpoint := [⟨149, true, (155467/1000000)⟩, ⟨359, true, (51733/200000)⟩, ⟨157, true, (92801/500000)⟩, ⟨259, true, (247127/1000000)⟩, ⟨57, true, (3069/20000)⟩, ⟨456, true, (109363/1000000)⟩, ⟨28, true, (114989/1000000)⟩, ⟨578, true, (164213/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [40, 7, 82, 68, 38], ⟨457, true, (196853/1000000)⟩⟩, ⟨.polynomial 12, [7, 77, 16, 86, 52], ⟨38, true, (3033/25000)⟩⟩, ⟨.polynomial 14, [17, 65, 45, 67, 28], ⟨68, true, (198957/1000000)⟩⟩, ⟨.polynomial 15, [22, 66, 35, 68, 29], ⟨268, true, (208353/1000000)⟩⟩, ⟨.polynomial 63, [87, 32, 6, 49, 86, 18, 27], ⟨127, true, (35563/200000)⟩⟩, ⟨.polynomial 18, [23, 87, 42, 95, 92, 17, 58], ⟨37, true, (44197/200000)⟩⟩, ⟨.polynomial 20, [93, 25, 74, 96, 22, 88, 59], ⟨78, true, (246791/1000000)⟩⟩, ⟨.polynomial 56, [21, 89, 71, 97, 35, 90, 17], ⟨17, true, (183781/1000000)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (183781/1000000)⟩, ⟨78, true, (246791/1000000)⟩, ⟨37, true, (44197/200000)⟩, ⟨127, true, (35563/200000)⟩, ⟨268, true, (208353/1000000)⟩, ⟨68, true, (198957/1000000)⟩, ⟨38, true, (3033/25000)⟩, ⟨457, true, (196853/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 57, [74, 48, 8, 90, 79, 3, 54], ⟨279, true, (37593/250000)⟩⟩, ⟨.polynomial 64, [33, 94, 82, 28, 10, 41, 59], ⟨357, true, (173903/1000000)⟩⟩, ⟨.polynomial 22, [100, 79, 25, 94, 16, 15, 61], ⟨46, true, (117739/1000000)⟩⟩, ⟨.polynomial 23, [101, 79, 30, 98, 17, 10, 69], ⟨247, true, (161811/1000000)⟩⟩, ⟨.polynomial 65, [24, 75, 88, 45, 97, 41, 63], ⟨367, true, (60301/500000)⟩⟩, ⟨.polynomial 70, [30, 72, 59], ⟨15, false, (61157/100000)⟩⟩, ⟨.polynomial 29, [18, 42, 43], ⟨56, true, (41303/100000)⟩⟩, ⟨.polynomial 66, [73, 8, 22], ⟨57, false, (300317/1000000)⟩⟩]
def state45 : List Endpoint := [⟨57, false, (300317/1000000)⟩, ⟨56, true, (41303/100000)⟩, ⟨15, false, (61157/100000)⟩, ⟨367, true, (60301/500000)⟩, ⟨247, true, (161811/1000000)⟩, ⟨46, true, (117739/1000000)⟩, ⟨357, true, (173903/1000000)⟩, ⟨279, true, (37593/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 66, [20, 9, 23], ⟨58, true, (728667/1000000)⟩⟩, ⟨.polynomial 67, [51, 99, 7], ⟨235, true, (48657/100000)⟩⟩, ⟨.polynomial 32, [6, 100, 17], ⟨245, true, (28229/62500)⟩⟩, ⟨.polynomial 33, [103, 15, 88], ⟨248, true, (394353/1000000)⟩⟩, ⟨.polynomial 68, [102, 71, 27], ⟨278, false, (100121/250000)⟩⟩, ⟨.polynomial 59, [101, 98, 26], ⟨345, true, (295363/1000000)⟩⟩, ⟨.polynomial 35, [102, 9, 92], ⟨347, true, (153301/500000)⟩⟩, ⟨.polynomial 38, [44, 54], ⟨26, false, (296667/1000000)⟩⟩]
def state46 : List Endpoint := [⟨26, false, (296667/1000000)⟩, ⟨347, true, (153301/500000)⟩, ⟨345, true, (295363/1000000)⟩, ⟨278, false, (100121/250000)⟩, ⟨248, true, (394353/1000000)⟩, ⟨245, true, (28229/62500)⟩, ⟨235, true, (48657/100000)⟩, ⟨58, true, (728667/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨26, false, (296667/1000000)⟩, ⟨347, true, (153301/500000)⟩, ⟨345, true, (295363/1000000)⟩, ⟨278, false, (100121/250000)⟩, ⟨248, true, (394353/1000000)⟩, ⟨245, true, (28229/62500)⟩, ⟨235, true, (48657/100000)⟩, ⟨58, true, (728667/1000000)⟩, ⟨57, false, (300317/1000000)⟩, ⟨56, true, (41303/100000)⟩, ⟨15, false, (61157/100000)⟩, ⟨367, true, (60301/500000)⟩, ⟨247, true, (161811/1000000)⟩, ⟨46, true, (117739/1000000)⟩, ⟨357, true, (173903/1000000)⟩, ⟨279, true, (37593/250000)⟩, ⟨17, true, (183781/1000000)⟩, ⟨78, true, (246791/1000000)⟩, ⟨37, true, (44197/200000)⟩, ⟨268, true, (208353/1000000)⟩, ⟨68, true, (198957/1000000)⟩, ⟨38, true, (3033/25000)⟩, ⟨457, true, (196853/1000000)⟩, ⟨359, true, (51733/200000)⟩, ⟨157, true, (92801/500000)⟩, ⟨259, true, (247127/1000000)⟩, ⟨57, true, (3069/20000)⟩, ⟨28, true, (114989/1000000)⟩, ⟨578, true, (164213/500000)⟩, ⟨139, true, (318661/1000000)⟩, ⟨256, true, (381253/1000000)⟩, ⟨234, true, (192351/500000)⟩, ⟨258, true, (745677/1000000)⟩, ⟨236, true, (99351/500000)⟩, ⟨27, true, (13027/125000)⟩, ⟨67, true, (58577/500000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 35, 37, 43, 46, 49, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [2], ⟨135, false, (704637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 15, 27, 19, 78, 30, 58], ⟨179, true, (132863/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [53, 24, 28, 80, 84, 33, 8], ⟨237, true, (220823/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [54, 25, 29, 81, 39, 78, 33], ⟨267, true, (146137/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [55, 26, 30, 82, 31, 8, 36], ⟨278, true, (137241/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, false⟩, [54, 61, 25, 14, 15, 53], ⟨16, false, (318431/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 0,2, true⟩, [0, 61, 41, 22, 59, 6], ⟨27, false, (269571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [54, 78, 82, 40, 12, 9], ⟨456, true, (27419/250000)⟩⟩]
def state47 : List Endpoint := [⟨456, true, (27419/250000)⟩, ⟨27, false, (269571/1000000)⟩, ⟨16, false, (318431/500000)⟩, ⟨278, true, (137241/500000)⟩, ⟨267, true, (146137/1000000)⟩, ⟨237, true, (220823/1000000)⟩, ⟨179, true, (132863/1000000)⟩, ⟨135, false, (704637/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [55, 79, 83, 41, 33, 31, 70], ⟨569, true, (2799/20000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [54, 73, 24, 6, 39, 77, 0], ⟨567, true, (71379/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [53, 70, 29, 85, 44, 88, 27], ⟨67, true, (11723/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [53, 39, 6, 84, 92, 18], ⟨57, true, (38403/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [54, 40, 7, 85, 54], ⟨578, false, (113607/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 37, 79, 27, 95, 94, 93], ⟨27, true, (10423/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [54, 70, 79, 82, 13, 53], ⟨136, false, (535433/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 70, 26, 81, 38, 72, 6], ⟨579, true, (129929/1000000)⟩⟩]
def state48 : List Endpoint := [⟨579, true, (129929/1000000)⟩, ⟨136, false, (535433/1000000)⟩, ⟨27, true, (10423/100000)⟩, ⟨578, false, (113607/250000)⟩, ⟨57, true, (38403/250000)⟩, ⟨67, true, (11723/100000)⟩, ⟨567, true, (71379/500000)⟩, ⟨569, true, (2799/20000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 70, 72, 6, 95, 34, 37], ⟨36, true, (231149/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [4, 71, 73, 7, 25, 66], ⟨56, false, (289317/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [5, 72, 74, 8, 25, 35], ⟨68, true, (19963/100000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [6, 73, 75, 9, 25, 16, 95], ⟨236, true, (24963/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,7, false⟩, [7, 74, 76, 10, 93, 23], ⟨267, false, (217531/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,8, false⟩, [8, 75, 77, 11, 53, 16], ⟨268, true, (104389/500000)⟩⟩, ⟨.polynomial 0, [18, 76], ⟨258, true, (745987/1000000)⟩⟩, ⟨.polynomial 44, [6, 36, 94], ⟨34, true, (13809/31250)⟩⟩]
def state49 : List Endpoint := [⟨34, true, (13809/31250)⟩, ⟨258, true, (745987/1000000)⟩, ⟨268, true, (104389/500000)⟩, ⟨267, false, (217531/1000000)⟩, ⟨236, true, (24963/125000)⟩, ⟨68, true, (19963/100000)⟩, ⟨56, false, (289317/500000)⟩, ⟨36, true, (231149/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 69, [102, 12, 46], ⟨45, true, (88693/200000)⟩⟩, ⟨.polynomial 45, [38, 6, 85], ⟨48, true, (410369/1000000)⟩⟩, ⟨.polynomial 1, [14, 43, 54], ⟨58, true, (728829/1000000)⟩⟩, ⟨.polynomial 46, [43, 16, 82], ⟨16, true, (394011/1000000)⟩⟩, ⟨.polynomial 47, [8, 103, 99], ⟨234, true, (48213/125000)⟩⟩, ⟨.polynomial 48, [26, 102, 43], ⟨235, true, (243863/500000)⟩⟩, ⟨.polynomial 60, [103, 26, 20], ⟨256, true, (76379/200000)⟩⟩, ⟨.polynomial 50, [73, 9, 87], ⟨256, false, (130033/250000)⟩⟩]
def state50 : List Endpoint := [⟨256, false, (130033/250000)⟩, ⟨256, true, (76379/200000)⟩, ⟨235, true, (243863/500000)⟩, ⟨234, true, (48213/125000)⟩, ⟨16, true, (394011/1000000)⟩, ⟨58, true, (728829/1000000)⟩, ⟨48, true, (410369/1000000)⟩, ⟨45, true, (88693/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨256, false, (130033/250000)⟩, ⟨256, true, (76379/200000)⟩, ⟨235, true, (243863/500000)⟩, ⟨234, true, (48213/125000)⟩, ⟨16, true, (394011/1000000)⟩, ⟨58, true, (728829/1000000)⟩, ⟨48, true, (410369/1000000)⟩, ⟨45, true, (88693/200000)⟩, ⟨34, true, (13809/31250)⟩, ⟨258, true, (745987/1000000)⟩, ⟨267, false, (217531/1000000)⟩, ⟨236, true, (24963/125000)⟩, ⟨56, false, (289317/500000)⟩, ⟨579, true, (129929/1000000)⟩, ⟨27, true, (10423/100000)⟩, ⟨578, false, (113607/250000)⟩, ⟨67, true, (11723/100000)⟩, ⟨567, true, (71379/500000)⟩, ⟨456, true, (27419/250000)⟩, ⟨27, false, (269571/1000000)⟩, ⟨278, true, (137241/500000)⟩, ⟨267, true, (146137/1000000)⟩, ⟨237, true, (220823/1000000)⟩, ⟨179, true, (132863/1000000)⟩, ⟨135, false, (704637/1000000)⟩, ⟨347, true, (153301/500000)⟩, ⟨278, false, (100121/250000)⟩, ⟨245, true, (28229/62500)⟩, ⟨247, true, (161811/1000000)⟩, ⟨78, true, (246791/1000000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31, 33, 35, 37, 44, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 2, [65, 62, 18], ⟨345, true, (73919/250000)⟩⟩, ⟨.polynomial 51, [61, 59, 24], ⟨139, true, (318863/1000000)⟩⟩, ⟨.polynomial 52, [19, 52, 50], ⟨578, true, (164379/500000)⟩⟩, ⟨.polynomial 3, [79, 12, 78, 73, 43], ⟨28, true, (28757/250000)⟩⟩, ⟨.polynomial 54, [31, 69, 73, 3, 45], ⟨456, true, (54861/500000)⟩⟩, ⟨.polynomial 6, [80, 2, 10, 72, 41], ⟨57, true, (76851/500000)⟩⟩, ⟨.polynomial 7, [33, 57, 74, 62, 37], ⟨259, true, (247741/1000000)⟩⟩, ⟨.polynomial 61, [75, 4, 74, 59, 43], ⟨157, true, (185749/1000000)⟩⟩]
def state51 : List Endpoint := [⟨157, true, (185749/1000000)⟩, ⟨259, true, (247741/1000000)⟩, ⟨57, true, (76851/500000)⟩, ⟨456, true, (54861/500000)⟩, ⟨28, true, (28757/250000)⟩, ⟨578, true, (164379/500000)⟩, ⟨139, true, (318863/1000000)⟩, ⟨345, true, (73919/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 8, [7, 59, 71, 64, 39], ⟨359, true, (258793/1000000)⟩⟩, ⟨.polynomial 55, [75, 60, 7, 66, 33], ⟨149, true, (9731/62500)⟩⟩, ⟨.polynomial 62, [38, 7, 77, 63, 36], ⟨457, true, (9881/50000)⟩⟩, ⟨.polynomial 12, [7, 72, 16, 81, 47], ⟨38, true, (60757/500000)⟩⟩, ⟨.polynomial 14, [17, 60, 41, 62, 27], ⟨68, true, (199663/1000000)⟩⟩, ⟨.polynomial 15, [22, 61, 33, 63, 28], ⟨268, true, (208841/1000000)⟩⟩, ⟨.polynomial 63, [82, 30, 6, 44, 81, 18, 26], ⟨127, true, (178263/1000000)⟩⟩, ⟨.polynomial 18, [23, 82, 40, 90, 87, 17, 53], ⟨37, true, (27701/125000)⟩⟩]
def state52 : List Endpoint := [⟨37, true, (27701/125000)⟩, ⟨127, true, (178263/1000000)⟩, ⟨268, true, (208841/1000000)⟩, ⟨68, true, (199663/1000000)⟩, ⟨38, true, (60757/500000)⟩, ⟨457, true, (9881/50000)⟩, ⟨149, true, (9731/62500)⟩, ⟨359, true, (258793/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 20, [88, 25, 69, 91, 22, 83, 54], ⟨78, true, (123507/500000)⟩⟩, ⟨.polynomial 56, [21, 84, 66, 92, 33, 85, 17], ⟨17, true, (23027/125000)⟩⟩, ⟨.polynomial 57, [69, 46, 8, 85, 74, 3, 49], ⟨279, true, (6027/40000)⟩⟩, ⟨.polynomial 64, [32, 89, 77, 28, 10, 39, 54], ⟨357, true, (174179/1000000)⟩⟩, ⟨.polynomial 22, [95, 74, 25, 89, 16, 15, 56], ⟨46, true, (58987/500000)⟩⟩, ⟨.polynomial 23, [96, 74, 30, 93, 17, 10, 64], ⟨247, true, (161953/1000000)⟩⟩, ⟨.polynomial 65, [24, 70, 83, 43, 92, 39, 58], ⟨367, true, (60473/500000)⟩⟩, ⟨.polynomial 70, [30, 67, 54], ⟨15, false, (609511/1000000)⟩⟩]
def state53 : List Endpoint := [⟨15, false, (609511/1000000)⟩, ⟨367, true, (60473/500000)⟩, ⟨247, true, (161953/1000000)⟩, ⟨46, true, (58987/500000)⟩, ⟨357, true, (174179/1000000)⟩, ⟨279, true, (6027/40000)⟩, ⟨17, true, (23027/125000)⟩, ⟨78, true, (123507/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 29, [18, 40, 41], ⟨56, true, (41369/100000)⟩⟩, ⟨.polynomial 66, [68, 8, 22], ⟨57, false, (149881/500000)⟩⟩, ⟨.polynomial 66, [20, 9, 23], ⟨58, true, (364737/500000)⟩⟩, ⟨.polynomial 67, [49, 94, 7], ⟨235, true, (244001/500000)⟩⟩, ⟨.polynomial 32, [6, 95, 17], ⟨245, true, (452573/1000000)⟩⟩, ⟨.polynomial 33, [98, 15, 83], ⟨248, true, (394841/1000000)⟩⟩, ⟨.polynomial 68, [97, 66, 27], ⟨278, false, (50019/125000)⟩⟩, ⟨.polynomial 59, [96, 93, 26], ⟨345, true, (147861/500000)⟩⟩]
def state54 : List Endpoint := [⟨345, true, (147861/500000)⟩, ⟨278, false, (50019/125000)⟩, ⟨248, true, (394841/1000000)⟩, ⟨245, true, (452573/1000000)⟩, ⟨235, true, (244001/500000)⟩, ⟨58, true, (364737/500000)⟩, ⟨57, false, (149881/500000)⟩, ⟨56, true, (41369/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 35, [97, 9, 87], ⟨347, true, (153473/500000)⟩⟩, ⟨.polynomial 38, [43, 52], ⟨26, false, (147681/500000)⟩⟩, ⟨.polynomial 42, [2], ⟨135, false, (352139/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 15, 29, 19, 106, 33, 86], ⟨179, true, (33241/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [81, 25, 30, 108, 112, 39, 8], ⟨237, true, (22139/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [82, 26, 31, 109, 67, 106, 38], ⟨267, true, (73137/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [83, 27, 32, 110, 34, 8, 47], ⟨278, true, (274779/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, false⟩, [82, 89, 26, 14, 15, 81], ⟨16, false, (159071/250000)⟩⟩]
def state55 : List Endpoint := [⟨16, false, (159071/250000)⟩, ⟨278, true, (274779/1000000)⟩, ⟨267, true, (73137/500000)⟩, ⟨237, true, (22139/100000)⟩, ⟨179, true, (33241/250000)⟩, ⟨135, false, (352139/500000)⟩, ⟨26, false, (147681/500000)⟩, ⟨347, true, (153473/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨16, false, (159071/250000)⟩, ⟨278, true, (274779/1000000)⟩, ⟨267, true, (73137/500000)⟩, ⟨237, true, (22139/100000)⟩, ⟨179, true, (33241/250000)⟩, ⟨135, false, (352139/500000)⟩, ⟨26, false, (147681/500000)⟩, ⟨347, true, (153473/500000)⟩, ⟨345, true, (147861/500000)⟩, ⟨278, false, (50019/125000)⟩, ⟨245, true, (452573/1000000)⟩, ⟨235, true, (244001/500000)⟩, ⟨58, true, (364737/500000)⟩, ⟨57, false, (149881/500000)⟩, ⟨367, true, (60473/500000)⟩, ⟨247, true, (161953/1000000)⟩, ⟨46, true, (58987/500000)⟩, ⟨357, true, (174179/1000000)⟩, ⟨279, true, (6027/40000)⟩, ⟨17, true, (23027/125000)⟩, ⟨78, true, (123507/500000)⟩, ⟨37, true, (27701/125000)⟩, ⟨268, true, (208841/1000000)⟩, ⟨38, true, (60757/500000)⟩, ⟨457, true, (9881/50000)⟩, ⟨359, true, (258793/1000000)⟩, ⟨157, true, (185749/1000000)⟩, ⟨259, true, (247741/1000000)⟩, ⟨578, true, (164379/500000)⟩, ⟨256, true, (76379/200000)⟩, ⟨258, true, (745987/1000000)⟩, ⟨236, true, (24963/125000)⟩, ⟨27, true, (10423/100000)⟩, ⟨67, true, (11723/100000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 32, 33, 37, 41, 49, 51, 54, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 0,2, true⟩, [0, 53, 33, 19, 51, 6], ⟨27, false, (269123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [46, 70, 74, 32, 11, 9], ⟨456, true, (54931/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [47, 71, 75, 33, 29, 27, 62], ⟨569, true, (140059/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [46, 65, 21, 6, 32, 69, 0], ⟨567, true, (71453/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 62, 26, 77, 36, 80, 24], ⟨67, true, (23453/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [45, 33, 6, 76, 84, 17], ⟨57, true, (6151/40000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [46, 34, 7, 77, 46], ⟨578, false, (454131/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 33, 71, 24, 87, 86, 85], ⟨27, true, (26059/250000)⟩⟩]
def state56 : List Endpoint := [⟨27, true, (26059/250000)⟩, ⟨578, false, (454131/1000000)⟩, ⟨57, true, (6151/40000)⟩, ⟨67, true, (23453/200000)⟩, ⟨567, true, (71453/500000)⟩, ⟨569, true, (140059/1000000)⟩, ⟨456, true, (54931/500000)⟩, ⟨27, false, (269123/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [46, 62, 71, 74, 13, 45], ⟨136, false, (21409/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 62, 23, 73, 34, 64, 6], ⟨579, true, (2031/15625)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 62, 64, 6, 87, 31, 33], ⟨36, true, (231463/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [4, 63, 65, 7, 24, 58], ⟨56, false, (289163/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [5, 64, 66, 8, 24, 32], ⟨68, true, (199971/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [6, 65, 67, 9, 24, 16, 87], ⟨236, true, (200183/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,7, false⟩, [7, 66, 68, 10, 85, 23], ⟨267, false, (3394/15625)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,8, false⟩, [8, 67, 69, 11, 45, 16], ⟨268, true, (209039/1000000)⟩⟩]
def state57 : List Endpoint := [⟨268, true, (209039/1000000)⟩, ⟨267, false, (3394/15625)⟩, ⟨236, true, (200183/1000000)⟩, ⟨68, true, (199971/1000000)⟩, ⟨56, false, (289163/500000)⟩, ⟨36, true, (231463/1000000)⟩, ⟨579, true, (2031/15625)⟩, ⟨136, false, (21409/40000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 0, [18, 68], ⟨258, true, (186531/250000)⟩⟩, ⟨.polynomial 44, [6, 33, 86], ⟨34, true, (442437/1000000)⟩⟩, ⟨.polynomial 69, [94, 12, 42], ⟨45, true, (88879/200000)⟩⟩, ⟨.polynomial 45, [35, 6, 77], ⟨48, true, (82189/200000)⟩⟩, ⟨.polynomial 1, [14, 40, 48], ⟨58, true, (729547/1000000)⟩⟩, ⟨.polynomial 46, [40, 16, 74], ⟨16, true, (394481/1000000)⟩⟩, ⟨.polynomial 47, [8, 95, 91], ⟨234, true, (386183/1000000)⟩⟩, ⟨.polynomial 48, [26, 94, 40], ⟨235, true, (488569/1000000)⟩⟩]
def state58 : List Endpoint := [⟨235, true, (488569/1000000)⟩, ⟨234, true, (386183/1000000)⟩, ⟨16, true, (394481/1000000)⟩, ⟨58, true, (729547/1000000)⟩, ⟨48, true, (82189/200000)⟩, ⟨45, true, (88879/200000)⟩, ⟨34, true, (442437/1000000)⟩, ⟨258, true, (186531/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 60, [95, 26, 20], ⟨256, true, (19109/50000)⟩⟩, ⟨.polynomial 50, [65, 9, 79], ⟨256, false, (519871/1000000)⟩⟩, ⟨.polynomial 2, [95, 92, 24], ⟨345, true, (147931/500000)⟩⟩, ⟨.polynomial 51, [91, 89, 31], ⟨139, true, (79741/250000)⟩⟩, ⟨.polynomial 52, [24, 82, 80], ⟨578, true, (164453/500000)⟩⟩, ⟨.polynomial 3, [109, 12, 108, 103, 73], ⟨28, true, (23009/200000)⟩⟩, ⟨.polynomial 54, [40, 99, 103, 3, 75], ⟨456, true, (54941/500000)⟩⟩, ⟨.polynomial 6, [110, 2, 10, 102, 71], ⟨57, true, (19227/125000)⟩⟩]
def state59 : List Endpoint := [⟨57, true, (19227/125000)⟩, ⟨456, true, (54941/500000)⟩, ⟨28, true, (23009/200000)⟩, ⟨578, true, (164453/500000)⟩, ⟨139, true, (79741/250000)⟩, ⟨345, true, (147931/500000)⟩, ⟨256, false, (519871/1000000)⟩, ⟨256, true, (19109/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨57, true, (19227/125000)⟩, ⟨456, true, (54941/500000)⟩, ⟨28, true, (23009/200000)⟩, ⟨578, true, (164453/500000)⟩, ⟨139, true, (79741/250000)⟩, ⟨345, true, (147931/500000)⟩, ⟨256, false, (519871/1000000)⟩, ⟨256, true, (19109/50000)⟩, ⟨235, true, (488569/1000000)⟩, ⟨234, true, (386183/1000000)⟩, ⟨16, true, (394481/1000000)⟩, ⟨58, true, (729547/1000000)⟩, ⟨48, true, (82189/200000)⟩, ⟨45, true, (88879/200000)⟩, ⟨34, true, (442437/1000000)⟩, ⟨258, true, (186531/250000)⟩, ⟨267, false, (3394/15625)⟩, ⟨236, true, (200183/1000000)⟩, ⟨56, false, (289163/500000)⟩, ⟨579, true, (2031/15625)⟩, ⟨27, true, (26059/250000)⟩, ⟨578, false, (454131/1000000)⟩, ⟨67, true, (23453/200000)⟩, ⟨567, true, (71453/500000)⟩, ⟨27, false, (269123/1000000)⟩, ⟨278, true, (274779/1000000)⟩, ⟨267, true, (73137/500000)⟩, ⟨237, true, (22139/100000)⟩, ⟨135, false, (352139/500000)⟩, ⟨347, true, (153473/500000)⟩, ⟨278, false, (50019/125000)⟩, ⟨245, true, (452573/1000000)⟩, ⟨247, true, (161953/1000000)⟩, ⟨78, true, (123507/500000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 24, 25, 27, 28, 31, 33, 34, 35, 37, 39, 41, 42, 47, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 7, [31, 55, 72, 60, 35], ⟨259, true, (248017/1000000)⟩⟩, ⟨.polynomial 61, [73, 4, 72, 57, 41], ⟨157, true, (92907/500000)⟩⟩, ⟨.polynomial 8, [7, 57, 69, 62, 37], ⟨359, true, (258849/1000000)⟩⟩, ⟨.polynomial 55, [73, 58, 7, 64, 31], ⟨149, true, (38949/250000)⟩⟩, ⟨.polynomial 62, [36, 7, 75, 61, 34], ⟨457, true, (4949/25000)⟩⟩, ⟨.polynomial 12, [7, 70, 16, 79, 45], ⟨38, true, (121601/1000000)⟩⟩, ⟨.polynomial 14, [17, 58, 39, 60, 27], ⟨68, true, (99993/500000)⟩⟩, ⟨.polynomial 15, [22, 59, 32, 61, 28], ⟨268, true, (209067/1000000)⟩⟩]
def state60 : List Endpoint := [⟨268, true, (209067/1000000)⟩, ⟨68, true, (99993/500000)⟩, ⟨38, true, (121601/1000000)⟩, ⟨457, true, (4949/25000)⟩, ⟨149, true, (38949/250000)⟩, ⟨359, true, (258849/1000000)⟩, ⟨157, true, (92907/500000)⟩, ⟨259, true, (248017/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 63, [80, 30, 6, 42, 79, 18, 26], ⟨127, true, (17847/100000)⟩⟩, ⟨.polynomial 18, [23, 80, 38, 88, 85, 17, 51], ⟨37, true, (221907/1000000)⟩⟩, ⟨.polynomial 20, [86, 25, 67, 89, 22, 81, 52], ⟨78, true, (123559/500000)⟩⟩, ⟨.polynomial 56, [21, 82, 64, 90, 33, 83, 17], ⟨17, true, (184417/1000000)⟩⟩, ⟨.polynomial 57, [67, 44, 8, 83, 72, 3, 47], ⟨279, true, (150811/1000000)⟩⟩, ⟨.polynomial 64, [32, 87, 75, 28, 10, 38, 52], ⟨357, true, (34861/200000)⟩⟩, ⟨.polynomial 22, [93, 72, 25, 87, 16, 15, 54], ⟨46, true, (369/3125)⟩⟩, ⟨.polynomial 23, [94, 72, 30, 91, 17, 10, 62], ⟨247, true, (5063/31250)⟩⟩]
def state61 : List Endpoint := [⟨247, true, (5063/31250)⟩, ⟨46, true, (369/3125)⟩, ⟨357, true, (34861/200000)⟩, ⟨279, true, (150811/1000000)⟩, ⟨17, true, (184417/1000000)⟩, ⟨78, true, (123559/500000)⟩, ⟨37, true, (221907/1000000)⟩, ⟨127, true, (17847/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 65, [24, 68, 81, 42, 90, 39, 56], ⟨367, true, (24221/200000)⟩⟩, ⟨.polynomial 70, [30, 65, 52], ⟨15, false, (608581/1000000)⟩⟩, ⟨.polynomial 29, [18, 40, 41], ⟨56, true, (413987/1000000)⟩⟩, ⟨.polynomial 66, [66, 8, 22], ⟨57, false, (29951/100000)⟩⟩, ⟨.polynomial 66, [20, 9, 23], ⟨58, true, (9123/12500)⟩⟩, ⟨.polynomial 67, [48, 92, 7], ⟨235, true, (97739/200000)⟩⟩, ⟨.polynomial 32, [6, 93, 17], ⟨245, true, (28311/62500)⟩⟩, ⟨.polynomial 33, [96, 15, 81], ⟨248, true, (395067/1000000)⟩⟩]
def state62 : List Endpoint := [⟨248, true, (395067/1000000)⟩, ⟨245, true, (28311/62500)⟩, ⟨235, true, (97739/200000)⟩, ⟨58, true, (9123/12500)⟩, ⟨57, false, (29951/100000)⟩, ⟨56, true, (413987/1000000)⟩, ⟨15, false, (608581/1000000)⟩, ⟨367, true, (24221/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 68, [95, 64, 27], ⟨278, false, (100001/250000)⟩⟩, ⟨.polynomial 59, [94, 91, 26], ⟨345, true, (147941/500000)⟩⟩, ⟨.polynomial 35, [95, 9, 85], ⟨347, true, (61421/200000)⟩⟩, ⟨.polynomial 38, [43, 51], ⟨26, false, (294759/1000000)⟩⟩, ⟨.polynomial 42, [2], ⟨135, false, (352059/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 15, 29, 19, 104, 33, 84], ⟨179, true, (33253/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [79, 25, 30, 106, 110, 39, 8], ⟨237, true, (221659/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [80, 26, 31, 107, 65, 104, 38], ⟨267, true, (73167/500000)⟩⟩]
def state63 : List Endpoint := [⟨267, true, (73167/500000)⟩, ⟨237, true, (221659/1000000)⟩, ⟨179, true, (33253/250000)⟩, ⟨135, false, (352059/500000)⟩, ⟨26, false, (294759/1000000)⟩, ⟨347, true, (61421/200000)⟩, ⟨345, true, (147941/500000)⟩, ⟨278, false, (100001/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [81, 27, 32, 108, 34, 8, 47], ⟨278, true, (137457/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, false⟩, [80, 87, 26, 14, 15, 79], ⟨16, false, (31801/50000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 0,2, true⟩, [0, 87, 56, 22, 85, 6], ⟨27, false, (53783/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [80, 104, 108, 52, 12, 9], ⟨456, true, (13743/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [81, 105, 109, 53, 35, 33, 96], ⟨569, true, (35027/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [80, 99, 24, 6, 44, 103, 0], ⟨567, true, (142973/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [79, 96, 30, 111, 58, 114, 27], ⟨67, true, (117281/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [79, 42, 6, 110, 118, 18], ⟨57, true, (153849/1000000)⟩⟩]
def state64 : List Endpoint := [⟨57, true, (153849/1000000)⟩, ⟨67, true, (117281/1000000)⟩, ⟨567, true, (142973/1000000)⟩, ⟨569, true, (35027/250000)⟩, ⟨456, true, (13743/125000)⟩, ⟨27, false, (53783/200000)⟩, ⟨16, false, (31801/50000)⟩, ⟨278, true, (137457/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨57, true, (153849/1000000)⟩, ⟨67, true, (117281/1000000)⟩, ⟨567, true, (142973/1000000)⟩, ⟨569, true, (35027/250000)⟩, ⟨456, true, (13743/125000)⟩, ⟨27, false, (53783/200000)⟩, ⟨278, true, (137457/500000)⟩, ⟨267, true, (73167/500000)⟩, ⟨237, true, (221659/1000000)⟩, ⟨179, true, (33253/250000)⟩, ⟨135, false, (352059/500000)⟩, ⟨347, true, (61421/200000)⟩, ⟨278, false, (100001/250000)⟩, ⟨245, true, (28311/62500)⟩, ⟨235, true, (97739/200000)⟩, ⟨58, true, (9123/12500)⟩, ⟨57, false, (29951/100000)⟩, ⟨367, true, (24221/200000)⟩, ⟨247, true, (5063/31250)⟩, ⟨46, true, (369/3125)⟩, ⟨357, true, (34861/200000)⟩, ⟨17, true, (184417/1000000)⟩, ⟨78, true, (123559/500000)⟩, ⟨37, true, (221907/1000000)⟩, ⟨38, true, (121601/1000000)⟩, ⟨457, true, (4949/25000)⟩, ⟨359, true, (258849/1000000)⟩, ⟨157, true, (92907/500000)⟩, ⟨578, true, (164453/500000)⟩, ⟨258, true, (186531/250000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 30, 34, 35, 37, 38, 43, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [36, 28, 6, 67, 36], ⟨578, false, (113499/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 28, 61, 21, 77, 76, 75], ⟨27, true, (52119/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [36, 52, 61, 64, 12, 35], ⟨136, false, (535133/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 52, 20, 63, 29, 54, 6], ⟨579, true, (130009/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [3, 52, 54, 6, 77, 27, 28], ⟨36, true, (28951/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [4, 53, 55, 7, 21, 48], ⟨56, false, (289093/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [5, 54, 56, 8, 21, 28], ⟨68, true, (200127/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [6, 55, 57, 9, 21, 15, 77], ⟨236, true, (50103/250000)⟩⟩]
def state65 : List Endpoint := [⟨236, true, (50103/250000)⟩, ⟨68, true, (200127/1000000)⟩, ⟨56, false, (289093/500000)⟩, ⟨36, true, (28951/125000)⟩, ⟨579, true, (130009/1000000)⟩, ⟨136, false, (535133/1000000)⟩, ⟨27, true, (52119/500000)⟩, ⟨578, false, (113499/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,7, false⟩, [7, 56, 58, 10, 75, 20], ⟨267, false, (108537/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,8, false⟩, [8, 57, 59, 11, 38, 15], ⟨268, true, (209157/1000000)⟩⟩, ⟨.polynomial 0, [17, 58], ⟨258, true, (93273/125000)⟩⟩, ⟨.polynomial 44, [6, 30, 76], ⟨34, true, (6917/15625)⟩⟩, ⟨.polynomial 69, [84, 12, 37], ⟨45, true, (444809/1000000)⟩⟩, ⟨.polynomial 45, [32, 6, 67], ⟨48, true, (411207/1000000)⟩⟩, ⟨.polynomial 1, [14, 36, 42], ⟨58, true, (729873/1000000)⟩⟩, ⟨.polynomial 46, [36, 16, 64], ⟨16, true, (197349/500000)⟩⟩]
def state66 : List Endpoint := [⟨16, true, (197349/500000)⟩, ⟨58, true, (729873/1000000)⟩, ⟨48, true, (411207/1000000)⟩, ⟨45, true, (444809/1000000)⟩, ⟨34, true, (6917/15625)⟩, ⟨258, true, (93273/125000)⟩, ⟨268, true, (209157/1000000)⟩, ⟨267, false, (108537/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 47, [8, 85, 81], ⟨234, true, (96603/250000)⟩⟩, ⟨.polynomial 48, [25, 84, 37], ⟨235, true, (122241/250000)⟩⟩, ⟨.polynomial 60, [85, 25, 20], ⟨256, true, (382307/1000000)⟩⟩, ⟨.polynomial 50, [55, 9, 69], ⟨256, false, (519753/1000000)⟩⟩, ⟨.polynomial 2, [85, 82, 24], ⟨345, true, (36993/125000)⟩⟩, ⟨.polynomial 51, [81, 79, 30], ⟨139, true, (79753/250000)⟩⟩, ⟨.polynomial 52, [24, 72, 70], ⟨578, true, (328973/1000000)⟩⟩, ⟨.polynomial 3, [99, 12, 98, 93, 63], ⟨28, true, (28763/250000)⟩⟩]
def state67 : List Endpoint := [⟨28, true, (28763/250000)⟩, ⟨578, true, (328973/1000000)⟩, ⟨139, true, (79753/250000)⟩, ⟨345, true, (36993/125000)⟩, ⟨256, false, (519753/1000000)⟩, ⟨256, true, (382307/1000000)⟩, ⟨235, true, (122241/250000)⟩, ⟨234, true, (96603/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 54, [37, 89, 93, 3, 65], ⟨456, true, (54977/500000)⟩⟩, ⟨.polynomial 6, [100, 2, 10, 92, 61], ⟨57, true, (153867/1000000)⟩⟩, ⟨.polynomial 7, [39, 77, 94, 82, 57], ⟨259, true, (248139/1000000)⟩⟩, ⟨.polynomial 61, [95, 4, 94, 79, 63], ⟨157, true, (46461/250000)⟩⟩, ⟨.polynomial 8, [7, 79, 91, 84, 59], ⟨359, true, (129437/500000)⟩⟩, ⟨.polynomial 55, [95, 80, 7, 86, 39], ⟨149, true, (155841/1000000)⟩⟩, ⟨.polynomial 62, [48, 7, 97, 83, 42], ⟨457, true, (6191/31250)⟩⟩, ⟨.polynomial 14, [16, 79, 53, 81, 30], ⟨68, true, (100067/500000)⟩⟩]
def state68 : List Endpoint := [⟨68, true, (100067/500000)⟩, ⟨457, true, (6191/31250)⟩, ⟨149, true, (155841/1000000)⟩, ⟨359, true, (129437/500000)⟩, ⟨157, true, (46461/250000)⟩, ⟨259, true, (248139/1000000)⟩, ⟨57, true, (153867/1000000)⟩, ⟨456, true, (54977/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 15, [21, 80, 38, 82, 31], ⟨268, true, (209169/1000000)⟩⟩, ⟨.polynomial 63, [101, 34, 5, 63, 100, 17, 27], ⟨127, true, (35713/200000)⟩⟩, ⟨.polynomial 18, [22, 101, 45, 109, 106, 16, 72], ⟨37, true, (111023/500000)⟩⟩, ⟨.polynomial 20, [107, 24, 88, 110, 21, 102, 73], ⟨78, true, (49433/200000)⟩⟩, ⟨.polynomial 56, [20, 103, 85, 111, 37, 104, 16], ⟨17, true, (184509/1000000)⟩⟩, ⟨.polynomial 57, [88, 55, 7, 104, 93, 3, 68], ⟨279, true, (150873/1000000)⟩⟩, ⟨.polynomial 64, [34, 108, 96, 27, 9, 44, 73], ⟨357, true, (87181/500000)⟩⟩, ⟨.polynomial 22, [114, 93, 24, 108, 15, 14, 75], ⟨46, true, (7383/62500)⟩⟩]
def state69 : List Endpoint := [⟨46, true, (7383/62500)⟩, ⟨357, true, (87181/500000)⟩, ⟨279, true, (150873/1000000)⟩, ⟨17, true, (184509/1000000)⟩, ⟨78, true, (49433/200000)⟩, ⟨37, true, (111023/500000)⟩, ⟨127, true, (35713/200000)⟩, ⟨268, true, (209169/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨46, true, (7383/62500)⟩, ⟨357, true, (87181/500000)⟩, ⟨279, true, (150873/1000000)⟩, ⟨17, true, (184509/1000000)⟩, ⟨78, true, (49433/200000)⟩, ⟨37, true, (111023/500000)⟩, ⟨268, true, (209169/1000000)⟩, ⟨68, true, (100067/500000)⟩, ⟨457, true, (6191/31250)⟩, ⟨359, true, (129437/500000)⟩, ⟨259, true, (248139/1000000)⟩, ⟨57, true, (153867/1000000)⟩, ⟨456, true, (54977/500000)⟩, ⟨28, true, (28763/250000)⟩, ⟨578, true, (328973/1000000)⟩, ⟨139, true, (79753/250000)⟩, ⟨256, true, (382307/1000000)⟩, ⟨235, true, (122241/250000)⟩, ⟨234, true, (96603/250000)⟩, ⟨45, true, (444809/1000000)⟩, ⟨258, true, (93273/125000)⟩, ⟨267, false, (108537/500000)⟩, ⟨236, true, (50103/250000)⟩, ⟨27, true, (52119/500000)⟩, ⟨67, true, (117281/1000000)⟩, ⟨567, true, (142973/1000000)⟩, ⟨27, false, (53783/200000)⟩, ⟨267, true, (73167/500000)⟩, ⟨237, true, (221659/1000000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨18, false, (23343/31250)⟩, ⟨58, false, (437767/500000)⟩, ⟨14, false, (23343/31250)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨12, false, (406705089/1250000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 27, 29, 31, 32, 38, 41, 42, 45, 47, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 23, [73, 52, 20, 71, 13, 8, 42], ⟨247, true, (40511/250000)⟩⟩, ⟨.polynomial 65, [18, 48, 61, 28, 70, 26, 36], ⟨367, true, (121177/1000000)⟩⟩, ⟨.polynomial 70, [21, 45, 32], ⟨15, false, (608167/1000000)⟩⟩, ⟨.polynomial 29, [14, 27, 28], ⟨56, true, (414121/1000000)⟩⟩, ⟨.polynomial 66, [46, 8, 18], ⟨57, false, (74849/250000)⟩⟩, ⟨.polynomial 66, [16, 9, 19], ⟨58, true, (146001/200000)⟩⟩, ⟨.polynomial 67, [34, 72, 7], ⟨235, true, (489021/1000000)⟩⟩, ⟨.polynomial 32, [6, 73, 15], ⟨245, true, (113289/250000)⟩⟩]
def state70 : List Endpoint := [⟨245, true, (113289/250000)⟩, ⟨235, true, (489021/1000000)⟩, ⟨58, true, (146001/200000)⟩, ⟨57, false, (74849/250000)⟩, ⟨56, true, (414121/1000000)⟩, ⟨15, false, (608167/1000000)⟩, ⟨367, true, (121177/1000000)⟩, ⟨247, true, (40511/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 33, [76, 14, 61], ⟨248, true, (395169/1000000)⟩⟩, ⟨.polynomial 68, [75, 44, 23], ⟨278, false, (399937/1000000)⟩⟩, ⟨.polynomial 59, [74, 71, 22], ⟨345, true, (147977/500000)⟩⟩, ⟨.polynomial 38, [32, 37], ⟨26, false, (58897/200000)⟩⟩, ⟨.polynomial 42, [1], ⟨135, false, (352023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 14, 24, 18, 83, 28, 63], ⟨179, true, (133033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [58, 22, 25, 85, 88, 32, 7], ⟨237, true, (110893/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [59, 23, 26, 86, 44, 83, 31], ⟨267, true, (146361/1000000)⟩⟩]
def state71 : List Endpoint := [⟨267, true, (146361/1000000)⟩, ⟨237, true, (110893/500000)⟩, ⟨179, true, (133033/1000000)⟩, ⟨135, false, (352023/500000)⟩, ⟨26, false, (58897/200000)⟩, ⟨345, true, (147977/500000)⟩, ⟨278, false, (399937/1000000)⟩, ⟨248, true, (395169/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [60, 24, 27, 87, 29, 7, 36], ⟨278, true, (10999/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, false⟩, [59, 66, 24, 13, 14, 58], ⟨16, false, (317951/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 0,2, true⟩, [0, 66, 42, 21, 64, 6], ⟨27, false, (268821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [59, 83, 87, 41, 11, 8], ⟨456, true, (109981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [60, 84, 88, 42, 30, 29, 75], ⟨569, true, (14013/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [59, 78, 23, 6, 37, 82, 0], ⟨567, true, (143003/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [58, 75, 28, 90, 45, 93, 26], ⟨67, true, (14661/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [58, 37, 6, 89, 96, 17], ⟨57, true, (76941/500000)⟩⟩]
def state72 : List Endpoint := [⟨57, true, (76941/500000)⟩, ⟨67, true, (14661/125000)⟩, ⟨567, true, (143003/1000000)⟩, ⟨569, true, (14013/100000)⟩, ⟨456, true, (109981/1000000)⟩, ⟨27, false, (268821/1000000)⟩, ⟨16, false, (317951/500000)⟩, ⟨278, true, (10999/40000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨57, true, (76941/500000)⟩, ⟨67, true, (14661/125000)⟩, ⟨567, true, (143003/1000000)⟩, ⟨569, true, (14013/100000)⟩, ⟨456, true, (109981/1000000)⟩, ⟨27, false, (268821/1000000)⟩, ⟨278, true, (10999/40000)⟩, ⟨267, true, (146361/1000000)⟩, ⟨237, true, (110893/500000)⟩, ⟨179, true, (133033/1000000)⟩, ⟨135, false, (352023/500000)⟩, ⟨278, false, (399937/1000000)⟩, ⟨248, true, (395169/1000000)⟩, ⟨245, true, (113289/250000)⟩, ⟨235, true, (489021/1000000)⟩, ⟨58, true, (146001/200000)⟩, ⟨57, false, (74849/250000)⟩, ⟨367, true, (121177/1000000)⟩, ⟨247, true, (40511/250000)⟩, ⟨46, true, (7383/62500)⟩, ⟨357, true, (87181/500000)⟩, ⟨17, true, (184509/1000000)⟩, ⟨78, true, (49433/200000)⟩, ⟨359, true, (129437/500000)⟩, ⟨578, true, (328973/1000000)⟩, ⟨258, true, (93273/125000)⟩, ⟨26, true, (128641/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (91691/500000)⟩, ⟨138, false, (75798070777/125000000000)⟩, ⟨358, false, (441292411/1000000000)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (178338210969/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 33, 38, 44, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [32, 24, 6, 58, 33, 12], ⟨247, false, (66253/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [33, 25, 7, 59, 33], ⟨578, false, (90787/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [32, 43, 52, 55, 12, 31], ⟨136, false, (535091/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 43, 20, 54, 26, 45, 6], ⟨579, true, (6501/50000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [2, 43, 45, 6, 20, 41], ⟨56, false, (578123/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [3, 44, 46, 7, 20, 27], ⟨68, true, (200197/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [4, 45, 47, 8, 20, 14, 67], ⟨236, true, (200519/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,8, false⟩, [5, 46, 48, 9, 32, 13], ⟨268, true, (20921/100000)⟩⟩]
def state73 : List Endpoint := [⟨268, true, (20921/100000)⟩, ⟨236, true, (200519/1000000)⟩, ⟨68, true, (200197/1000000)⟩, ⟨56, false, (578123/1000000)⟩, ⟨579, true, (6501/50000)⟩, ⟨136, false, (535091/1000000)⟩, ⟨578, false, (90787/200000)⟩, ⟨247, false, (66253/250000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 0, [15, 47], ⟨258, true, (746211/1000000)⟩⟩, ⟨.polynomial 45, [28, 3, 54], ⟨48, true, (16453/40000)⟩⟩, ⟨.polynomial 1, [10, 32, 34], ⟨58, true, (36501/50000)⟩⟩, ⟨.polynomial 46, [32, 12, 51], ⟨16, true, (394797/1000000)⟩⟩, ⟨.polynomial 47, [5, 72, 68], ⟨234, true, (386519/1000000)⟩⟩, ⟨.polynomial 48, [21, 71, 33], ⟨235, true, (122287/250000)⟩⟩, ⟨.polynomial 60, [72, 21, 16], ⟨256, true, (95591/250000)⟩⟩, ⟨.polynomial 50, [47, 7, 56], ⟨256, false, (5197/10000)⟩⟩]
def state74 : List Endpoint := [⟨256, false, (5197/10000)⟩, ⟨256, true, (95591/250000)⟩, ⟨235, true, (122287/250000)⟩, ⟨234, true, (386519/1000000)⟩, ⟨16, true, (394797/1000000)⟩, ⟨58, true, (36501/50000)⟩, ⟨48, true, (16453/40000)⟩, ⟨258, true, (746211/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 2, [72, 69, 20], ⟨345, true, (295981/1000000)⟩⟩, ⟨.polynomial 51, [68, 66, 26], ⟨139, true, (319033/1000000)⟩⟩, ⟨.polynomial 52, [20, 59, 57], ⟨578, true, (329003/1000000)⟩⟩, ⟨.polynomial 3, [85, 10, 84, 80, 54], ⟨28, true, (23011/200000)⟩⟩, ⟨.polynomial 54, [33, 76, 80, 3, 56], ⟨456, true, (21997/200000)⟩⟩, ⟨.polynomial 6, [86, 2, 10, 79, 53], ⟨57, true, (15389/100000)⟩⟩, ⟨.polynomial 7, [35, 64, 81, 69, 49], ⟨259, true, (124097/500000)⟩⟩, ⟨.polynomial 61, [82, 4, 81, 66, 55], ⟨157, true, (185857/1000000)⟩⟩]
def state75 : List Endpoint := [⟨157, true, (185857/1000000)⟩, ⟨259, true, (124097/500000)⟩, ⟨57, true, (15389/100000)⟩, ⟨456, true, (21997/200000)⟩, ⟨28, true, (23011/200000)⟩, ⟨578, true, (329003/1000000)⟩, ⟨139, true, (319033/1000000)⟩, ⟨345, true, (295981/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 8, [7, 66, 78, 71, 51], ⟨359, true, (129443/500000)⟩⟩, ⟨.polynomial 55, [82, 67, 7, 73, 35], ⟨149, true, (155861/1000000)⟩⟩, ⟨.polynomial 62, [44, 7, 84, 70, 37], ⟨457, true, (198181/1000000)⟩⟩, ⟨.polynomial 15, [18, 66, 33, 68, 25], ⟨268, true, (41843/200000)⟩⟩, ⟨.polynomial 63, [87, 29, 4, 54, 86, 16, 23], ⟨127, true, (178607/1000000)⟩⟩, ⟨.polynomial 20, [92, 20, 73, 94, 19, 87, 62], ⟨78, true, (123593/500000)⟩⟩, ⟨.polynomial 56, [18, 88, 70, 95, 31, 89, 14], ⟨17, true, (3691/20000)⟩⟩, ⟨.polynomial 71, [59, 89, 71, 44, 77, 90, 15], ⟨147, true, (178953/1000000)⟩⟩]
def state76 : List Endpoint := [⟨147, true, (178953/1000000)⟩, ⟨17, true, (3691/20000)⟩, ⟨78, true, (123593/500000)⟩, ⟨127, true, (178607/1000000)⟩, ⟨268, true, (41843/200000)⟩, ⟨457, true, (198181/1000000)⟩, ⟨149, true, (155861/1000000)⟩, ⟨359, true, (129443/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨147, true, (178953/1000000)⟩, ⟨17, true, (3691/20000)⟩, ⟨78, true, (123593/500000)⟩, ⟨127, true, (178607/1000000)⟩, ⟨268, true, (41843/200000)⟩, ⟨457, true, (198181/1000000)⟩, ⟨149, true, (155861/1000000)⟩, ⟨359, true, (129443/500000)⟩, ⟨259, true, (124097/500000)⟩, ⟨57, true, (15389/100000)⟩, ⟨456, true, (21997/200000)⟩, ⟨28, true, (23011/200000)⟩, ⟨578, true, (329003/1000000)⟩, ⟨256, true, (95591/250000)⟩, ⟨235, true, (122287/250000)⟩, ⟨234, true, (386519/1000000)⟩, ⟨258, true, (746211/1000000)⟩, ⟨236, true, (200519/1000000)⟩, ⟨579, true, (6501/50000)⟩, ⟨247, false, (66253/250000)⟩, ⟨67, true, (14661/125000)⟩, ⟨567, true, (143003/1000000)⟩, ⟨27, false, (268821/1000000)⟩, ⟨278, true, (10999/40000)⟩, ⟨267, true, (146361/1000000)⟩, ⟨237, true, (110893/500000)⟩, ⟨247, true, (40511/250000)⟩, ⟨145, false, (153/500)⟩, ⟨289, false, (875499/1000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 23, 25, 28, 31, 33, 34, 37, 38, 39, 40, 50, 59, 63, 64, 66, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 57, [36, 26, 6, 47, 40, 3, 27], ⟨279, true, (1509/10000)⟩⟩, ⟨.polynomial 64, [19, 50, 42, 17, 8, 24, 29], ⟨357, true, (43597/250000)⟩⟩, ⟨.polynomial 65, [16, 35, 44, 26, 51, 23, 31], ⟨367, true, (121211/1000000)⟩⟩, ⟨.polynomial 72, [25, 54, 22], ⟨24, false, (440833/1000000)⟩⟩, ⟨.polynomial 28, [55, 5, 4], ⟨14, true, (456503/1000000)⟩⟩, ⟨.polynomial 66, [14, 7, 17], ⟨58, true, (730079/1000000)⟩⟩, ⟨.polynomial 73, [7, 26, 40], ⟨16, true, (197419/500000)⟩⟩, ⟨.polynomial 67, [32, 54, 5], ⟨235, true, (244587/500000)⟩⟩]
def state77 : List Endpoint := [⟨235, true, (244587/500000)⟩, ⟨16, true, (197419/500000)⟩, ⟨58, true, (730079/1000000)⟩, ⟨14, true, (456503/1000000)⟩, ⟨24, false, (440833/1000000)⟩, ⟨367, true, (121211/1000000)⟩, ⟨357, true, (43597/250000)⟩, ⟨279, true, (1509/10000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 33, [56, 12, 46], ⟨248, true, (79043/200000)⟩⟩, ⟨.polynomial 59, [54, 52, 19], ⟨345, true, (59197/200000)⟩⟩, ⟨.polynomial 35, [55, 7, 49], ⟨347, true, (307211/1000000)⟩⟩, ⟨.polynomial 42, [1], ⟨135, false, (140803/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [44, 17, 21, 63, 65, 27, 4], ⟨237, true, (55461/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [45, 18, 22, 64, 24, 4, 29], ⟨278, true, (137501/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [45, 59, 62, 31, 22, 21, 54], ⟨569, true, (140139/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [45, 56, 14, 2, 28, 58, 0], ⟨567, true, (17877/125000)⟩⟩]
def state78 : List Endpoint := [⟨567, true, (17877/125000)⟩, ⟨569, true, (140139/1000000)⟩, ⟨278, true, (137501/500000)⟩, ⟨237, true, (55461/250000)⟩, ⟨135, false, (140803/200000)⟩, ⟨347, true, (307211/1000000)⟩, ⟨345, true, (59197/200000)⟩, ⟨248, true, (79043/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [45, 28, 2, 63, 45], ⟨578, false, (113477/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [0, 50, 52, 1, 11, 19], ⟨68, true, (200229/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [1, 51, 53, 2, 10, 5, 67], ⟨236, true, (200569/1000000)⟩⟩]
def state79 : List Endpoint := [⟨236, true, (200569/1000000)⟩, ⟨68, true, (200229/1000000)⟩, ⟨578, false, (113477/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[1, 3]), (1,[0, 1]), (-1,[0]), ((440833/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-730079/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-456503/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-386519/1000000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-244587/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-79043/200000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-746211/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor11 : Polynomial := [((140803/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor12 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-129443/500000),[])]
def factor14 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((140803/200000),[])]
def factor15 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-155861/1000000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-200569/1000000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-197419/500000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-307211/1000000),[])]
def factor23 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-200229/1000000),[])]
def factor26 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-329003/1000000),[])]
def factor32 : Polynomial := [(1,[5]),(-1,[3])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, false, (440833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,4)) ≤ (((440833/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (730079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((730079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (456503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((456503/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨234, true, (386519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((386519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (244587/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((244587/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (79043/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((79043/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (746211/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((746211/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (59197/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((59197/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (129443/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((129443/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (140803/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((140803/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (155861/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((155861/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (200569/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((200569/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (197419/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((197419/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (307211/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((307211/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (200229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((200229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (329003/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((329003/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((73597/500000),(88121/250000)), ((136359/1000000),(195079/1000000)), ((161397/250000),(763619/1000000)), ((619799/1000000),(741419/1000000)), ((619799/1000000),(741419/1000000)), ((623923/1000000),(829213/1000000)), ((716421/1000000),(816963/1000000)), ((95503/250000),(486577/1000000)), ((85299/200000),(105757/200000)), ((215377/500000),(28753/50000)), ((945899/1000000),1), ((73597/500000),(10421/40000)), ((98441/500000),(61011/125000)), ((402257/500000),1)]

def box0 : Box := [((62239/500000),(414939/1000000)), ((124501/1000000),(51967/125000)), ((140283/250000),(13619/15625)), ((555057/1000000),(847851/1000000)), ((555057/1000000),(847851/1000000)), ((580981/1000000),(435721/500000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((826573/1000000),1), ((62239/500000),(386511/1000000)), ((124501/1000000),(31657/55000)), ((145903/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62239/500000)⟩, ⟨1,0,false,(42459/100000)⟩, ⟨2,10,true,(826573/1000000)⟩, ⟨2,11,false,(386511/1000000)⟩, ⟨3,0,false,(414939/1000000)⟩, ⟨3,5,true,(580981/1000000)⟩, ⟨4,11,true,(62239/500000)⟩, ⟨5,1,false,(51967/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpmmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62239/500000),(414939/1000000)), ((124501/1000000),(52739/250000)), ((24547/40000),(217859/250000)), ((287947/500000),(847851/1000000)), ((555057/1000000),(847851/1000000)), ((580981/1000000),(435721/500000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((462153/500000),1), ((62239/500000),(150141/500000)), ((124501/1000000),(31657/55000)), ((145903/200000),1)]
def cutGroup1 : List Cut := [⟨5,2,true,(580381/1000000)⟩, ⟨6,1,false,(191221/500000)⟩, ⟨6,2,true,(24547/40000)⟩, ⟨7,3,true,(287947/500000)⟩, ⟨8,1,false,(52739/250000)⟩, ⟨8,10,true,(462153/500000)⟩, ⟨8,11,false,(150141/500000)⟩, ⟨9,2,false,(217859/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62239/500000),(414939/1000000)), ((124501/1000000),(52739/250000)), ((24547/40000),(396107/500000)), ((116459/200000),(847851/1000000)), ((555057/1000000),(769171/1000000)), ((580981/1000000),(855741/1000000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((462153/500000),1), ((62239/500000),(150141/500000)), ((124501/1000000),(517521/1000000)), ((384857/500000),1)]
def cutGroup2 : List Cut := [⟨10,2,false,(396107/500000)⟩, ⟨11,4,false,(154109/200000)⟩, ⟨12,3,true,(116459/200000)⟩, ⟨13,12,false,(517521/1000000)⟩, ⟨14,4,false,(769171/1000000)⟩, ⟨15,13,true,(147401/200000)⟩, ⟨16,5,false,(855741/1000000)⟩, ⟨16,13,true,(384857/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62239/500000),(402653/1000000)), ((124501/1000000),(52739/250000)), ((24547/40000),(396107/500000)), ((116459/200000),(847851/1000000)), ((555057/1000000),(769171/1000000)), ((580981/1000000),(855741/1000000)), ((649987/1000000),(864097/1000000)), ((81037/250000),(309091/500000)), ((381219/1000000),(295327/500000)), ((47611/125000),(643309/1000000)), ((462153/500000),1), ((62239/500000),(150141/500000)), ((124501/1000000),(517521/1000000)), ((384857/500000),1)]
def cutGroup3 : List Cut := [⟨17,7,true,(150191/500000)⟩, ⟨18,6,false,(217859/250000)⟩, ⟨19,0,false,(402653/1000000)⟩, ⟨20,6,false,(864097/1000000)⟩, ⟨21,8,false,(614307/1000000)⟩, ⟨22,8,false,(295327/500000)⟩, ⟨23,7,true,(81037/250000)⟩, ⟨24,9,false,(643309/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62239/500000),(402653/1000000)), ((124501/1000000),(52739/250000)), ((24547/40000),(396107/500000)), ((116459/200000),(847851/1000000)), ((555057/1000000),(769171/1000000)), ((116459/200000),(855741/1000000)), ((670917/1000000),(107379/125000)), ((324707/1000000),(122003/200000)), ((386281/1000000),(69211/125000)), ((196003/500000),(643309/1000000)), ((462153/500000),1), ((62239/500000),(150141/500000)), ((124501/1000000),(517521/1000000)), ((384857/500000),1)]
def cutGroup4 : List Cut := [⟨25,7,true,(324707/1000000)⟩, ⟨26,9,true,(196003/500000)⟩, ⟨27,7,false,(122003/200000)⟩, ⟨28,8,true,(386281/1000000)⟩, ⟨29,6,true,(670917/1000000)⟩, ⟨30,6,false,(107379/125000)⟩, ⟨31,8,false,(69211/125000)⟩, ⟨32,5,true,(116459/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((35099/250000),(402653/1000000)), ((130007/1000000),(52739/250000)), ((24547/40000),(396107/500000)), ((116459/200000),(769171/1000000)), ((116459/200000),(769171/1000000)), ((116459/200000),(855741/1000000)), ((670917/1000000),(107379/125000)), ((324707/1000000),(122003/200000)), ((386281/1000000),(69211/125000)), ((196003/500000),(643309/1000000)), ((462153/500000),1), ((139281/1000000),(150141/500000)), ((32451/250000),(517521/1000000)), ((384857/500000),1)]
def cutGroup5 : List Cut := [⟨33,0,true,(139281/1000000)⟩, ⟨34,11,true,(139281/1000000)⟩, ⟨35,12,true,(32451/250000)⟩, ⟨36,1,true,(32451/250000)⟩, ⟨37,3,false,(769171/1000000)⟩, ⟨37,4,true,(116459/200000)⟩, ⟨0,0,true,(35099/250000)⟩, ⟨38,1,true,(130007/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((35099/250000),(199619/500000)), ((130007/1000000),(200117/1000000)), ((15813/25000),(396107/500000)), ((74339/125000),(769171/1000000)), ((116459/200000),(769171/1000000)), ((596899/1000000),(855741/1000000)), ((670917/1000000),(107379/125000)), ((324707/1000000),(122003/200000)), ((386281/1000000),(69211/125000)), ((196003/500000),(643309/1000000)), ((462153/500000),1), ((140439/1000000),(150141/500000)), ((130007/1000000),(517521/1000000)), ((384857/500000),1)]
def cutGroup6 : List Cut := [⟨3,0,false,(199619/500000)⟩, ⟨3,5,true,(596899/1000000)⟩, ⟨39,12,true,(130007/1000000)⟩, ⟨4,11,true,(140439/1000000)⟩, ⟨5,2,true,(15813/25000)⟩, ⟨5,3,true,(583683/1000000)⟩, ⟨7,3,true,(74339/125000)⟩, ⟨8,1,false,(200117/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((35099/250000),(199619/500000)), ((130007/1000000),(200117/1000000)), ((15813/25000),(154653/200000)), ((18751/31250),(769171/1000000)), ((116459/200000),(376149/500000)), ((596899/1000000),(850553/1000000)), ((670917/1000000),(107379/125000)), ((324707/1000000),(122003/200000)), ((386281/1000000),(69211/125000)), ((196003/500000),(643309/1000000)), ((117467/125000),1), ((140439/1000000),(3421/12500)), ((130007/1000000),(24929/50000)), ((384857/500000),1)]
def cutGroup7 : List Cut := [⟨8,10,true,(117467/125000)⟩, ⟨8,11,false,(3421/12500)⟩, ⟨10,2,false,(154653/200000)⟩, ⟨11,4,false,(376369/500000)⟩, ⟨12,3,true,(18751/31250)⟩, ⟨13,12,false,(24929/50000)⟩, ⟨14,4,false,(376149/500000)⟩, ⟨16,5,false,(850553/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((35099/250000),(193587/500000)), ((130007/1000000),(200117/1000000)), ((15813/25000),(154653/200000)), ((18751/31250),(769171/1000000)), ((116459/200000),(376149/500000)), ((24151/40000),(850553/1000000)), ((670917/1000000),(851123/1000000)), ((21797/62500),(117421/200000)), ((386281/1000000),(69211/125000)), ((196003/500000),(621721/1000000)), ((117467/125000),1), ((140439/1000000),(3421/12500)), ((130007/1000000),(24929/50000)), ((790181/1000000),1)]
def cutGroup8 : List Cut := [⟨16,13,true,(790181/1000000)⟩, ⟨18,6,false,(213021/250000)⟩, ⟨19,0,false,(193587/500000)⟩, ⟨19,5,true,(24151/40000)⟩, ⟨20,6,false,(851123/1000000)⟩, ⟨23,7,true,(21797/62500)⟩, ⟨40,7,false,(117421/200000)⟩, ⟨24,9,false,(621721/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((2259/15625),(193587/500000)), ((130007/1000000),(200117/1000000)), ((15813/25000),(154653/200000)), ((18751/31250),(769171/1000000)), ((116459/200000),(376149/500000)), ((24151/40000),(850553/1000000)), ((174717/250000),(169271/200000)), ((21797/62500),(10613/20000)), ((51109/125000),(539291/1000000)), ((6421/15625),(621721/1000000)), ((117467/125000),1), ((2259/15625),(3421/12500)), ((130007/1000000),(24929/50000)), ((790181/1000000),1)]
def cutGroup9 : List Cut := [⟨26,9,true,(6421/15625)⟩, ⟨27,7,false,(10613/20000)⟩, ⟨28,8,true,(51109/125000)⟩, ⟨29,6,true,(174717/250000)⟩, ⟨30,6,false,(169271/200000)⟩, ⟨31,8,false,(539291/1000000)⟩, ⟨33,0,true,(2259/15625)⟩, ⟨34,11,true,(2259/15625)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((28993/200000),(15433/40000)), ((32951/250000),(200117/1000000)), ((15813/25000),(154653/200000)), ((18751/31250),(376149/500000)), ((18751/31250),(376149/500000)), ((76163/125000),(850553/1000000)), ((174717/250000),(169271/200000)), ((21797/62500),(10613/20000)), ((51109/125000),(539291/1000000)), ((6421/15625),(621721/1000000)), ((117467/125000),1), ((2259/15625),(3421/12500)), ((32933/250000),(24929/50000)), ((790181/1000000),1)]
def cutGroup10 : List Cut := [⟨35,12,true,(32933/250000)⟩, ⟨36,0,false,(15433/40000)⟩, ⟨36,1,true,(32933/250000)⟩, ⟨36,5,true,(76163/125000)⟩, ⟨37,3,false,(376149/500000)⟩, ⟨37,4,true,(18751/31250)⟩, ⟨0,0,true,(28993/200000)⟩, ⟨38,1,true,(32951/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((28993/200000),(15433/40000)), ((32951/250000),(195079/1000000)), ((161397/250000),(154653/200000)), ((1883/3125),(376149/500000)), ((18751/31250),(376149/500000)), ((609693/1000000),(850553/1000000)), ((174717/250000),(169271/200000)), ((21797/62500),(10613/20000)), ((51109/125000),(539291/1000000)), ((6421/15625),(621721/1000000)), ((945899/1000000),1), ((144981/1000000),(10421/40000)), ((32951/250000),(24929/50000)), ((790181/1000000),1)]
def cutGroup11 : List Cut := [⟨38,5,true,(609693/1000000)⟩, ⟨39,12,true,(32951/250000)⟩, ⟨4,11,true,(144981/1000000)⟩, ⟨5,2,true,(161397/250000)⟩, ⟨5,3,true,(1883/3125)⟩, ⟨8,1,false,(195079/1000000)⟩, ⟨8,10,true,(945899/1000000)⟩, ⟨8,11,false,(10421/40000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((28993/200000),(38093/100000)), ((32951/250000),(195079/1000000)), ((161397/250000),(763619/1000000)), ((76007/125000),(376149/500000)), ((18751/31250),(741419/1000000)), ((609693/1000000),(169489/200000)), ((174717/250000),(169271/200000)), ((21797/62500),(10613/20000)), ((51109/125000),(539291/1000000)), ((6421/15625),(621721/1000000)), ((945899/1000000),1), ((144981/1000000),(10421/40000)), ((32951/250000),(61011/125000)), ((402257/500000),1)]
def cutGroup12 : List Cut := [⟨10,2,false,(763619/1000000)⟩, ⟨11,4,false,(742553/1000000)⟩, ⟨12,3,true,(76007/125000)⟩, ⟨13,12,false,(61011/125000)⟩, ⟨14,4,false,(741419/1000000)⟩, ⟨16,5,false,(169489/200000)⟩, ⟨16,13,true,(402257/500000)⟩, ⟨19,0,false,(38093/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((28993/200000),(38093/100000)), ((32951/250000),(195079/1000000)), ((161397/250000),(763619/1000000)), ((619799/1000000),(376149/500000)), ((18751/31250),(741419/1000000)), ((15287/25000),(169489/200000)), ((174717/250000),(816963/1000000)), ((95503/250000),(486577/1000000)), ((51109/125000),(539291/1000000)), ((215377/500000),(28753/50000)), ((945899/1000000),1), ((144981/1000000),(10421/40000)), ((32951/250000),(61011/125000)), ((402257/500000),1)]
def cutGroup13 : List Cut := [⟨19,5,true,(15287/25000)⟩, ⟨20,6,false,(816963/1000000)⟩, ⟨21,3,true,(3853/6250)⟩, ⟨23,7,true,(95503/250000)⟩, ⟨24,9,false,(28753/50000)⟩, ⟨26,9,true,(215377/500000)⟩, ⟨27,3,true,(619799/1000000)⟩, ⟨27,7,false,(486577/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((73597/500000),(38093/100000)), ((32951/250000),(195079/1000000)), ((161397/250000),(763619/1000000)), ((619799/1000000),(376149/500000)), ((18751/31250),(741419/1000000)), ((619799/1000000),(829213/1000000)), ((716421/1000000),(816963/1000000)), ((95503/250000),(486577/1000000)), ((85299/200000),(105757/200000)), ((215377/500000),(28753/50000)), ((945899/1000000),1), ((73597/500000),(10421/40000)), ((98441/500000),(61011/125000)), ((402257/500000),1)]
def cutGroup14 : List Cut := [⟨28,8,true,(85299/200000)⟩, ⟨29,6,true,(716421/1000000)⟩, ⟨41,12,true,(98441/500000)⟩, ⟨31,8,false,(105757/200000)⟩, ⟨32,5,true,(619799/1000000)⟩, ⟨33,0,true,(73597/500000)⟩, ⟨34,11,true,(73597/500000)⟩, ⟨42,5,false,(829213/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨36,0,false,(88121/250000)⟩, ⟨36,1,true,(136359/1000000)⟩, ⟨36,5,true,(623923/1000000)⟩, ⟨37,3,false,(741419/1000000)⟩, ⟨37,4,true,(619799/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS hFPR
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (7,8,9) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-128524277829/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10043141817/50000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-129197300223/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-8938429149/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4053236141/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-12775276091/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-199899891807/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-114208412267/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6240296037/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-55371099519/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-23647996263/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4419914071/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-5098638883/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-14514537093/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-102007619919/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-109942909693/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-4117510233/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) false) := by
    apply Bracket.fact_intro (1,6,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((2486310897/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((23150766621/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (7,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((299487371597/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (1,8,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨578, false, (41576527667/100000000000)⟩, ⟨478, false, (2726328069/8000000000)⟩, ⟨457, false, (5798445451/20000000000)⟩, ⟨145, false, (94783652989/250000000000)⟩, ⟨135, false, (3748839547/5000000000)⟩, ⟨347, false, (24117712301/62500000000)⟩, ⟨134, false, (96566780891/125000000000)⟩, ⟨345, false, (373532454591/1000000000000)⟩, ⟨128, false, (46979204563/62500000000)⟩, ⟨258, false, (4953009579/6250000000)⟩, ⟨248, false, (20527882929/40000000000)⟩, ⟨124, false, (408620748977/500000000000)⟩, ⟨245, false, (7050067143/12500000000)⟩, ⟨239, false, (31363/50000)⟩, ⟨238, false, (326833823/2000000000)⟩, ⟨123, false, (26006607319/50000000000)⟩, ⟨235, false, (31363/50000)⟩, ⟨234, false, (23253124097/50000000000)⟩, ⟨18, false, (682019/1000000)⟩, ⟨58, false, (426403/500000)⟩, ⟨48, false, (23769/40000)⟩, ⟨14, false, (682019/1000000)⟩, ⟨45, false, (111977178721/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (334720843491/1000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (82432261247/500000000000)⟩, ⟨456, true, (104039528419/1000000000000)⟩, ⟨145, true, (112600816703/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (28270998729/250000000000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (624203425943/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨278, true, (23647996263/100000000000)⟩, ⟨268, true, (6240296037/50000000000)⟩, ⟨127, true, (114208412267/500000000000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (5474854189/12500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (19992707177/50000000000)⟩, ⟨236, true, (43024961027/250000000000)⟩, ⟨235, true, (450509/1000000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (359343122849/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (69615328703/500000000000)⟩, ⟨35, true, (159124447531/250000000000)⟩, ⟨34, true, (22615105837/50000000000)⟩, ⟨28, true, (69615328703/500000000000)⟩, ⟨27, true, (10144346307/100000000000)⟩, ⟨26, true, (8592026271/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (1296990421/6250000000)⟩, ⟨24, true, (42327589039/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (41576527667/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((41576527667/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (2726328069/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((2726328069/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (5798445451/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((5798445451/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (94783652989/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((94783652989/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (3748839547/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((3748839547/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (24117712301/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((24117712301/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (96566780891/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((96566780891/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (373532454591/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((373532454591/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (46979204563/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((46979204563/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (4953009579/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((4953009579/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (20527882929/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((20527882929/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (408620748977/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((408620748977/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (7050067143/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((7050067143/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (31363/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((31363/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (326833823/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((326833823/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (26006607319/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((26006607319/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (31363/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((31363/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (23253124097/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((23253124097/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (682019/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((682019/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (426403/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((426403/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (23769/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((23769/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (682019/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((682019/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (111977178721/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((111977178721/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (334720843491/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-334720843491/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (82432261247/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-82432261247/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (104039528419/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-104039528419/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (112600816703/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-112600816703/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,7,8) false (28270998729/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-28270998729/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (624203425943/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-624203425943/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,7,8) false (23647996263/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-23647996263/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,6,8) false (6240296037/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6240296037/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (114208412267/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-114208412267/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5474854189/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5474854189/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (19992707177/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-19992707177/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,6) true (43024961027/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-43024961027/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (450509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-450509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (359343122849/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-359343122849/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (69615328703/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-69615328703/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (159124447531/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-159124447531/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (22615105837/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-22615105837/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (69615328703/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-69615328703/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (10144346307/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-10144346307/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (8592026271/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-8592026271/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (1296990421/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-1296990421/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (42327589039/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-42327589039/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,2,8)]), (-1,[(2,6,7)]), (-1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(-1,[25, 578]), (1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,2,3,4⟩
def clause : Clause := [[(-1,[26, 346]), (-1,[36, 246]), (1,[46, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,4,5,7,8⟩
def clause : Clause := [[(-1,[456, 678]), (-1,[467, 568]), (1,[468, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,2,5,7⟩
def clause : Clause := [[(-1,[28, 578]), (1,[58, 278]), (-1,[78, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (1,[18, 578]), (-1,[78, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [[(-1,[258, 678]), (1,[268, 578]), (-1,[278, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,4,5,1,7⟩
def clause : Clause := [[(-1,[458, 178]), (1,[148, 578]), (-1,[478, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 4 2 5 7 8
def clause : Clause := [[(-1,[257, 48]), (-1,[578, 24]), (1,[278, 45]), (-1,[258, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 4 2 6 7 8
def clause : Clause := [[(1,[267, 48]), (-1,[678, 24]), (-1,[278, 46]), (-1,[268, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(-1,[137, 48]), (-1,[178, 34]), (1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 7 2 3 4 5
def clause : Clause := [[(-1,[234, 57]), (-1,[345, 27]), (1,[245, 37]), (-1,[235, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 7 2 3 4 6
def clause : Clause := [[(1,[234, 67]), (-1,[346, 27]), (-1,[246, 37]), (-1,[236, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 3 0 4 5 7
def clause : Clause := [[(1,[45, 237]), (-1,[457, 23]), (-1,[57, 234]), (-1,[47, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 5 0 1 7 8
def clause : Clause := [[(1,[17, 258]), (-1,[178, 25]), (-1,[78, 125]), (-1,[18, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(1,[147, 258]), (-1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 5 4 6 7 8
def clause : Clause := [[(-1,[467, 258]), (-1,[678, 245]), (1,[478, 256]), (-1,[468, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 5 1 6 7 8
def clause : Clause := [[(1,[167, 258]), (-1,[678, 125]), (-1,[178, 256]), (-1,[168, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 6 0 4 7 8
def clause : Clause := [[(-1,[47, 268]), (-1,[478, 26]), (-1,[78, 246]), (1,[48, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 5 0 1 7 8
def clause : Clause := [[(-1,[17, 458]), (-1,[178, 45]), (-1,[78, 145]), (1,[18, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 6 2 3 5 8
def clause : Clause := [[(1,[235, 468]), (-1,[358, 246]), (-1,[258, 346]), (1,[238, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 8 2 3 4 6
def clause : Clause := [[(-1,[234, 168]), (-1,[346, 128]), (-1,[246, 138]), (1,[236, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (1,[457, 128]), (-1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 8 2 4 5 7
def clause : Clause := [[(-1,[245, 678]), (1,[457, 268]), (-1,[257, 468]), (-1,[247, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 8 2 3 4 6
def clause : Clause := [[(-1,[234, 678]), (-1,[346, 278]), (-1,[246, 378]), (1,[236, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(-1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (3,2,0,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,2,4,6,7⟩
def clause : Clause := [[(1,[24, 67]), (-1,[26, 47]), (-1,[27, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(-1,[24, 457]), (1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,2,3,6,7⟩
def clause : Clause := [[(1,[234, 467]), (-1,[246, 347]), (-1,[247, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [[(-1,[26, 467]), (1,[46, 267]), (-1,[67, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (-1,[67, 268]), (1,[68, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,5,7,8⟩
def clause : Clause := [[(-1,[256, 678]), (-1,[267, 568]), (1,[268, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 4 2 5 6 7
def clause : Clause := [[(-1,[256, 47]), (-1,[567, 24]), (1,[267, 45]), (-1,[257, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 5) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 2) (W 8) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C64.terms (by
      have h := p.upper_area.2
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 23], ⟨267, false, (24079/125000)⟩⟩, ⟨.polynomial 1, [57, 55, 47], ⟨234, true, (358099/1000000)⟩⟩, ⟨.polynomial 1, [19, 56, 48], ⟨236, false, (279063/1000000)⟩⟩, ⟨.polynomial 2, [57, 52, 34], ⟨248, true, (62161/200000)⟩⟩, ⟨.polynomial 3, [13, 56, 30], ⟨278, false, (210241/500000)⟩⟩, ⟨.polynomial 4, [55, 53, 29], ⟨128, true, (69737/125000)⟩⟩, ⟨.polynomial 5, [52, 49, 42], ⟨345, true, (290039/1000000)⟩⟩, ⟨.polynomial 5, [14, 53, 50], ⟨456, false, (187533/1000000)⟩⟩]
def state0 : List Endpoint := [⟨456, false, (187533/1000000)⟩, ⟨345, true, (290039/1000000)⟩, ⟨128, true, (69737/125000)⟩, ⟨278, false, (210241/500000)⟩, ⟨248, true, (62161/200000)⟩, ⟨236, false, (279063/1000000)⟩, ⟨234, true, (358099/1000000)⟩, ⟨267, false, (24079/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [49, 47, 32], ⟨138, true, (299083/1000000)⟩⟩, ⟨.polynomial 7, [38, 36, 34], ⟨158, true, (6509/12500)⟩⟩, ⟨.polynomial 8, [10, 37, 33], ⟨567, false, (114883/500000)⟩⟩, ⟨.polynomial 9, [74, 54, 73, 57, 18], ⟨36, true, (271083/1000000)⟩⟩, ⟨.polynomial 10, [10, 55, 69, 58, 19], ⟨236, true, (100661/500000)⟩⟩, ⟨.polynomial 11, [82, 43, 73, 9, 33], ⟨247, true, (148011/1000000)⟩⟩, ⟨.polynomial 12, [77, 44, 74, 59, 19], ⟨48, true, (69887/200000)⟩⟩, ⟨.polynomial 13, [70, 61, 69, 8, 32], ⟨456, true, (3449/25000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (3449/25000)⟩, ⟨48, true, (69887/200000)⟩, ⟨247, true, (148011/1000000)⟩, ⟨236, true, (100661/500000)⟩, ⟨36, true, (271083/1000000)⟩, ⟨567, false, (114883/500000)⟩, ⟨158, true, (6509/12500)⟩, ⟨138, true, (299083/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [84, 42, 74, 68, 25], ⟨57, true, (154501/1000000)⟩⟩, ⟨.polynomial 15, [72, 45, 70, 50, 20], ⟨259, true, (102759/500000)⟩⟩, ⟨.polynomial 16, [11, 46, 62, 51, 21], ⟨359, true, (224259/1000000)⟩⟩, ⟨.polynomial 17, [66, 47, 59, 56, 23], ⟨149, true, (169883/1000000)⟩⟩, ⟨.polynomial 18, [86, 66, 8, 74, 17], ⟨46, true, (68077/500000)⟩⟩, ⟨.polynomial 19, [18, 13, 75, 64, 67], ⟨256, false, (469727/1000000)⟩⟩, ⟨.polynomial 20, [6, 45, 54, 49, 11], ⟨468, true, (93483/1000000)⟩⟩, ⟨.polynomial 21, [83, 49, 6, 53, 25], ⟨78, true, (7443/31250)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (7443/31250)⟩, ⟨468, true, (93483/1000000)⟩, ⟨256, false, (469727/1000000)⟩, ⟨46, true, (68077/500000)⟩, ⟨149, true, (169883/1000000)⟩, ⟨359, true, (224259/1000000)⟩, ⟨259, true, (102759/500000)⟩, ⟨57, true, (154501/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [88, 50, 0, 75, 43], ⟨278, true, (239373/1000000)⟩⟩, ⟨.polynomial 23, [83, 49, 1, 15, 25], ⟨18, true, (453537/1000000)⟩⟩, ⟨.polynomial 24, [77, 49, 1, 53, 26], ⟨268, true, (10439/50000)⟩⟩, ⟨.polynomial 25, [61, 51, 57, 17, 27], ⟨148, true, (46279/125000)⟩⟩, ⟨.polynomial 26, [12, 98, 71, 97, 74, 96, 35], ⟨26, true, (138707/1000000)⟩⟩, ⟨.polynomial 27, [81, 14, 55, 98, 80, 89, 51], ⟨278, true, (139391/500000)⟩⟩, ⟨.polynomial 27, [82, 15, 56, 99, 81, 90, 25], ⟨45, true, (46401/125000)⟩⟩, ⟨.polynomial 28, [54, 100, 1, 10, 4, 91, 30], ⟨48, true, (400017/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (400017/1000000)⟩, ⟨45, true, (46401/125000)⟩, ⟨278, true, (139391/500000)⟩, ⟨26, true, (138707/1000000)⟩, ⟨148, true, (46279/125000)⟩, ⟨268, true, (10439/50000)⟩, ⟨18, true, (453537/1000000)⟩, ⟨278, true, (239373/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [73, 0, 56, 95, 23, 92, 53], ⟨378, true, (31401/200000)⟩⟩, ⟨.polynomial 30, [31, 16, 26, 98, 90, 93, 45], ⟨37, true, (56137/250000)⟩⟩, ⟨.polynomial 31, [80, 99, 88, 0, 21, 94, 51], ⟨67, true, (13181/125000)⟩⟩, ⟨.polynomial 32, [70, 105, 18, 33, 95, 92, 57], ⟨237, true, (100517/500000)⟩⟩, ⟨.polynomial 33, [96, 87, 66, 104, 4, 88, 48], ⟨78, true, (283049/1000000)⟩⟩, ⟨.polynomial 34, [61, 105, 0, 90, 11, 89, 46], ⟨17, true, (58503/250000)⟩⟩, ⟨.polynomial 35, [62, 93, 68, 91, 10, 90, 47], ⟨147, true, (244569/1000000)⟩⟩, ⟨.polynomial 36, [71, 90, 62, 94, 16, 91, 40], ⟨256, true, (324017/1000000)⟩⟩]
def state4 : List Endpoint := [⟨256, true, (324017/1000000)⟩, ⟨147, true, (244569/1000000)⟩, ⟨17, true, (58503/250000)⟩, ⟨78, true, (283049/1000000)⟩, ⟨237, true, (100517/500000)⟩, ⟨67, true, (13181/125000)⟩, ⟨37, true, (56137/250000)⟩, ⟨378, true, (31401/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨256, true, (324017/1000000)⟩, ⟨147, true, (244569/1000000)⟩, ⟨17, true, (58503/250000)⟩, ⟨78, true, (283049/1000000)⟩, ⟨237, true, (100517/500000)⟩, ⟨67, true, (13181/125000)⟩, ⟨378, true, (31401/200000)⟩, ⟨45, true, (46401/125000)⟩, ⟨278, true, (139391/500000)⟩, ⟨26, true, (138707/1000000)⟩, ⟨268, true, (10439/50000)⟩, ⟨256, false, (469727/1000000)⟩, ⟨149, true, (169883/1000000)⟩, ⟨359, true, (224259/1000000)⟩, ⟨259, true, (102759/500000)⟩, ⟨57, true, (154501/1000000)⟩, ⟨456, true, (3449/25000)⟩, ⟨247, true, (148011/1000000)⟩, ⟨158, true, (6509/12500)⟩, ⟨138, true, (299083/1000000)⟩, ⟨456, false, (187533/1000000)⟩, ⟨345, true, (290039/1000000)⟩, ⟨128, true, (69737/125000)⟩, ⟨236, false, (279063/1000000)⟩, ⟨234, true, (358099/1000000)⟩, ⟨478, false, (2726328069/8000000000)⟩, ⟨457, false, (5798445451/20000000000)⟩, ⟨145, false, (94783652989/250000000000)⟩, ⟨347, false, (24117712301/62500000000)⟩, ⟨134, false, (96566780891/125000000000)⟩, ⟨345, false, (373532454591/1000000000000)⟩, ⟨128, false, (46979204563/62500000000)⟩, ⟨258, false, (4953009579/6250000000)⟩, ⟨248, false, (20527882929/40000000000)⟩, ⟨124, false, (408620748977/500000000000)⟩, ⟨239, false, (31363/50000)⟩, ⟨238, false, (326833823/2000000000)⟩, ⟨123, false, (26006607319/50000000000)⟩, ⟨235, false, (31363/50000)⟩, ⟨234, false, (23253124097/50000000000)⟩, ⟨18, false, (682019/1000000)⟩, ⟨58, false, (426403/500000)⟩, ⟨48, false, (23769/40000)⟩, ⟨14, false, (682019/1000000)⟩, ⟨45, false, (111977178721/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (112600816703/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (624203425943/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨127, true, (114208412267/500000000000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (5474854189/12500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (19992707177/50000000000)⟩, ⟨56, true, (359343122849/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (69615328703/500000000000)⟩, ⟨35, true, (159124447531/250000000000)⟩, ⟨28, true, (69615328703/500000000000)⟩, ⟨27, true, (10144346307/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (1296990421/6250000000)⟩, ⟨24, true, (42327589039/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 18, 20, 21, 22, 23, 24, 26, 30, 31, 32, 33, 34, 37, 38, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 72, 73, 74, 77, 78, 81, 82, 83, 84, 85, 86, 90, 91, 92, 93, 94, 95, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [45, 65, 46, 0, 47, 64, 32], ⟨167, true, (100337/1000000)⟩⟩, ⟨.polynomial 38, [70, 11, 51, 10, 4, 67, 43], ⟨267, true, (142099/1000000)⟩⟩, ⟨.polynomial 39, [51, 19, 14, 66, 54, 64, 29], ⟨279, true, (134007/1000000)⟩⟩, ⟨.polynomial 40, [5, 56, 49, 10, 6, 57, 43], ⟨457, true, (17599/100000)⟩⟩, ⟨.polynomial 41, [81, 20, 75, 70, 79, 65, 42], ⟨46, true, (145591/1000000)⟩⟩, ⟨.polynomial 42, [62, 71, 68, 66, 41, 25, 43], ⟨468, true, (95403/1000000)⟩⟩, ⟨.polynomial 43, [81, 56, 69, 75, 78, 2, 47], ⟨247, true, (34461/200000)⟩⟩, ⟨.polynomial 44, [75, 53, 12, 25, 22, 54, 47], ⟨567, true, (150577/1000000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (150577/1000000)⟩, ⟨247, true, (34461/200000)⟩, ⟨468, true, (95403/1000000)⟩, ⟨46, true, (145591/1000000)⟩, ⟨457, true, (17599/100000)⟩, ⟨279, true, (134007/1000000)⟩, ⟨267, true, (142099/1000000)⟩, ⟨167, true, (100337/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [32, 55, 69, 30, 74, 27, 31], ⟨148, true, (202467/500000)⟩⟩, ⟨.polynomial 46, [76, 55, 73, 0, 2, 27, 40], ⟨457, true, (218937/1000000)⟩⟩, ⟨.polynomial 47, [81, 55, 67, 15, 80, 2, 51], ⟨367, true, (32123/250000)⟩⟩, ⟨.polynomial 48, [78, 56, 75, 5, 4, 59, 37], ⟨268, true, (214137/1000000)⟩⟩, ⟨.polynomial 49, [36, 57, 73, 20, 78, 18, 37], ⟨236, true, (216647/1000000)⟩⟩, ⟨.polynomial 50, [34, 59, 67, 19, 72, 63, 42], ⟨578, true, (153057/500000)⟩⟩, ⟨.polynomial 51, [29, 17, 0], ⟨58, true, (46479/62500)⟩⟩, ⟨.polynomial 52, [2, 81, 76], ⟨234, true, (402647/1000000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (402647/1000000)⟩, ⟨58, true, (46479/62500)⟩, ⟨578, true, (153057/500000)⟩, ⟨236, true, (216647/1000000)⟩, ⟨268, true, (214137/1000000)⟩, ⟨367, true, (32123/250000)⟩, ⟨457, true, (218937/1000000)⟩, ⟨148, true, (202467/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [20, 13, 71], ⟨239, true, (428041/1000000)⟩⟩, ⟨.polynomial 54, [10, 81, 7], ⟨245, true, (242121/500000)⟩⟩, ⟨.polynomial 55, [84, 6, 12], ⟨248, true, (20127/50000)⟩⟩, ⟨.polynomial 56, [83, 17, 11], ⟨256, true, (96419/250000)⟩⟩, ⟨.polynomial 57, [82, 18, 19], ⟨126, true, (117713/250000)⟩⟩, ⟨.polynomial 58, [82, 79, 37], ⟨345, true, (8099/25000)⟩⟩, ⟨.polynomial 59, [83, 11, 73], ⟨347, true, (78623/250000)⟩⟩, ⟨.polynomial 60, [79, 29, 69], ⟨138, true, (68601/200000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (68601/200000)⟩, ⟨347, true, (78623/250000)⟩, ⟨345, true, (8099/25000)⟩, ⟨126, true, (117713/250000)⟩, ⟨256, true, (96419/250000)⟩, ⟨248, true, (20127/50000)⟩, ⟨245, true, (242121/500000)⟩, ⟨239, true, (428041/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨138, true, (68601/200000)⟩, ⟨347, true, (78623/250000)⟩, ⟨345, true, (8099/25000)⟩, ⟨126, true, (117713/250000)⟩, ⟨256, true, (96419/250000)⟩, ⟨248, true, (20127/50000)⟩, ⟨245, true, (242121/500000)⟩, ⟨239, true, (428041/1000000)⟩, ⟨234, true, (402647/1000000)⟩, ⟨58, true, (46479/62500)⟩, ⟨236, true, (216647/1000000)⟩, ⟨268, true, (214137/1000000)⟩, ⟨457, true, (218937/1000000)⟩, ⟨567, true, (150577/1000000)⟩, ⟨247, true, (34461/200000)⟩, ⟨46, true, (145591/1000000)⟩, ⟨167, true, (100337/1000000)⟩, ⟨147, true, (244569/1000000)⟩, ⟨17, true, (58503/250000)⟩, ⟨78, true, (283049/1000000)⟩, ⟨26, true, (138707/1000000)⟩, ⟨256, false, (469727/1000000)⟩, ⟨359, true, (224259/1000000)⟩, ⟨259, true, (102759/500000)⟩, ⟨57, true, (154501/1000000)⟩, ⟨158, true, (6509/12500)⟩, ⟨478, false, (2726328069/8000000000)⟩, ⟨347, false, (24117712301/62500000000)⟩, ⟨345, false, (373532454591/1000000000000)⟩, ⟨258, false, (4953009579/6250000000)⟩, ⟨248, false, (20527882929/40000000000)⟩, ⟨124, false, (408620748977/500000000000)⟩, ⟨239, false, (31363/50000)⟩, ⟨123, false, (26006607319/50000000000)⟩, ⟨235, false, (31363/50000)⟩, ⟨234, false, (23253124097/50000000000)⟩, ⟨18, false, (682019/1000000)⟩, ⟨58, false, (426403/500000)⟩, ⟨14, false, (682019/1000000)⟩, ⟨45, false, (111977178721/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (112600816703/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (5474854189/12500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (69615328703/500000000000)⟩, ⟨28, true, (69615328703/500000000000)⟩, ⟨27, true, (10144346307/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (1296990421/6250000000)⟩, ⟨24, true, (42327589039/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 19, 23, 25, 26, 27, 33, 35, 37, 38, 39, 42, 49, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 76, 78, 79, 80, 82, 84, 85, 87, 88, 89, 90, 93, 94, 96, 97, 98, 99, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [13, 42, 40], ⟨578, true, (336577/1000000)⟩⟩, ⟨.polynomial 62, [9, 28], ⟨237, true, (50153/200000)⟩⟩, ⟨.polynomial 63, [3, 30], ⟨357, true, (9983/50000)⟩⟩, ⟨.polynomial 64, [5], ⟨135, false, (16901/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [43, 16, 28, 58, 60, 9, 54], ⟨278, true, (304041/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [43, 22, 23, 59, 25, 58, 8], ⟨267, true, (80457/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 3,8, false⟩, [42, 47, 25, 24, 61, 6], ⟨378, true, (80669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [42, 56, 60, 17, 40, 38], ⟨126, false, (297201/500000)⟩⟩]
def state8 : List Endpoint := [⟨126, false, (297201/500000)⟩, ⟨378, true, (80669/500000)⟩, ⟨267, true, (80457/500000)⟩, ⟨278, true, (304041/1000000)⟩, ⟨135, false, (16901/25000)⟩, ⟨357, true, (9983/50000)⟩, ⟨237, true, (50153/200000)⟩, ⟨578, true, (336577/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [43, 57, 61, 18, 14, 10], ⟨456, true, (80809/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,7, false⟩, [44, 58, 62, 19, 23, 10], ⟨467, true, (48673/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,8, true⟩, [45, 59, 63, 20, 15, 58], ⟨468, true, (49547/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [46, 60, 64, 21, 34, 33, 54], ⟨569, true, (35437/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, true⟩, [46, 9, 63, 10, 19, 35], ⟨279, true, (18203/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [45, 58, 0, 11, 17, 60, 1], ⟨567, true, (155881/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [44, 3, 25, 67, 71, 68, 33], ⟨67, true, (12907/100000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,1, true⟩, [36, 1, 9, 66, 67, 18], ⟨127, true, (3801/15625)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (3801/15625)⟩, ⟨67, true, (12907/100000)⟩, ⟨567, true, (155881/1000000)⟩, ⟨279, true, (18203/125000)⟩, ⟨569, true, (35437/250000)⟩, ⟨468, true, (49547/500000)⟩, ⟨467, true, (48673/500000)⟩, ⟨456, true, (80809/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨127, true, (3801/15625)⟩, ⟨67, true, (12907/100000)⟩, ⟨468, true, (49547/500000)⟩, ⟨467, true, (48673/500000)⟩, ⟨456, true, (80809/500000)⟩, ⟨126, false, (297201/500000)⟩, ⟨378, true, (80669/500000)⟩, ⟨267, true, (80457/500000)⟩, ⟨278, true, (304041/1000000)⟩, ⟨135, false, (16901/25000)⟩, ⟨357, true, (9983/50000)⟩, ⟨578, true, (336577/1000000)⟩, ⟨347, true, (78623/250000)⟩, ⟨245, true, (242121/500000)⟩, ⟨58, true, (46479/62500)⟩, ⟨247, true, (34461/200000)⟩, ⟨46, true, (145591/1000000)⟩, ⟨167, true, (100337/1000000)⟩, ⟨158, true, (6509/12500)⟩, ⟨478, false, (2726328069/8000000000)⟩, ⟨345, false, (373532454591/1000000000000)⟩, ⟨258, false, (4953009579/6250000000)⟩, ⟨234, false, (23253124097/50000000000)⟩, ⟨58, false, (426403/500000)⟩, ⟨45, false, (111977178721/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨145, true, (112600816703/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (5474854189/12500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨28, true, (69615328703/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (1296990421/6250000000)⟩, ⟨24, true, (42327589039/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 22, 25, 30, 31, 32, 41, 42, 44, 45, 51, 53, 55, 56, 58, 60, 62, 63, 65, 67, 68, 69, 70, 72, 74, 75, 76, 77] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [21, 11, 8, 31, 37, 14], ⟨57, true, (87703/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,8, true⟩, [22, 12, 9, 32, 36, 24], ⟨78, false, (331397/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [23, 13, 10, 33, 23], ⟨278, false, (72581/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,1, false⟩, [24, 14, 11, 34, 35, 21], ⟨157, true, (247127/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,8, false⟩, [25, 15, 12, 35, 25], ⟨578, false, (395441/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [10, 22, 12, 5, 18, 32, 9], ⟨457, true, (233291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [26, 10, 35, 36, 45, 44, 43], ⟨26, true, (151049/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 3, 35, 17, 46, 44, 43], ⟨27, true, (108753/1000000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (108753/1000000)⟩, ⟨26, true, (151049/1000000)⟩, ⟨457, true, (233291/1000000)⟩, ⟨578, false, (395441/1000000)⟩, ⟨157, true, (247127/1000000)⟩, ⟨278, false, (72581/200000)⟩, ⟨78, false, (331397/1000000)⟩, ⟨57, true, (87703/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 3,7, true⟩, [27, 33, 10, 11, 20, 14], ⟨367, true, (32977/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,7, false⟩, [28, 34, 11, 12, 3, 20], ⟨567, true, (79903/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,7, false⟩, [5, 35, 36, 0, 9, 8], ⟨67, false, (134269/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,7, false⟩, [6, 36, 37, 1, 42, 8], ⟨267, false, (170337/1000000)⟩⟩, ⟨.polynomial 65, [11, 13, 2], ⟨56, true, (232141/500000)⟩⟩, ⟨.polynomial 66, [36, 0, 39], ⟨68, false, (73881/250000)⟩⟩, ⟨.polynomial 67, [29, 45, 8], ⟨245, true, (124649/250000)⟩⟩, ⟨.polynomial 68, [46, 22, 5], ⟨256, true, (10343/25000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (10343/25000)⟩, ⟨245, true, (124649/250000)⟩, ⟨68, false, (73881/250000)⟩, ⟨56, true, (232141/500000)⟩, ⟨267, false, (170337/1000000)⟩, ⟨67, false, (134269/1000000)⟩, ⟨567, true, (79903/500000)⟩, ⟨367, true, (32977/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨256, true, (10343/25000)⟩, ⟨245, true, (124649/250000)⟩, ⟨68, false, (73881/250000)⟩, ⟨267, false, (170337/1000000)⟩, ⟨67, false, (134269/1000000)⟩, ⟨367, true, (32977/250000)⟩, ⟨27, true, (108753/1000000)⟩, ⟨26, true, (151049/1000000)⟩, ⟨457, true, (233291/1000000)⟩, ⟨67, true, (12907/100000)⟩, ⟨467, true, (48673/500000)⟩, ⟨267, true, (80457/500000)⟩, ⟨46, true, (145591/1000000)⟩, ⟨234, false, (23253124097/50000000000)⟩, ⟨45, false, (111977178721/200000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 4, 5, 7, 8, 9, 10, 17, 19, 23, 32, 38, 40, 41, 42, 46, 47, 49, 50] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 69, [17, 5, 10], ⟨347, true, (161127/500000)⟩⟩, ⟨.polynomial 70, [8, 21, 7, 13, 5], ⟨24, true, (44509/200000)⟩⟩, ⟨.polynomial 71, [0, 10, 22, 3, 16], ⟨247, true, (43887/250000)⟩⟩, ⟨.polynomial 72, [22, 2, 0, 20, 16], ⟨467, true, (99547/1000000)⟩⟩, ⟨.polynomial 73, [11, 0, 13, 23, 7], ⟨46, true, (19843/125000)⟩⟩, ⟨.polynomial 74, [7, 8, 12, 20, 14], ⟨268, false, (140587/500000)⟩⟩, ⟨.polynomial 75, [6, 21, 17, 22, 0], ⟨567, true, (190063/1000000)⟩⟩, ⟨.polynomial 76, [10, 21, 0, 5, 25, 2, 27], ⟨256, false, (5149/12500)⟩⟩]
def state12 : List Endpoint := [⟨256, false, (5149/12500)⟩, ⟨567, true, (190063/1000000)⟩, ⟨268, false, (140587/500000)⟩, ⟨46, true, (19843/125000)⟩, ⟨467, true, (99547/1000000)⟩, ⟨247, true, (43887/250000)⟩, ⟨24, true, (44509/200000)⟩, ⟨347, true, (161127/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS hFPR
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  exact false_of_endpoints (index := areaIndex (2,5,6))
    (l := 8) (u := 0) (low := (10343/25000)) (high := (5149/12500))
    hstate12 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmpmmmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS hFPR
  exact Stage1.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmmmmp
