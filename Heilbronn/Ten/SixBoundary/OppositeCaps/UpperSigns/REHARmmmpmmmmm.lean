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

/-! The scalar contradiction of the RE/HA route Rmmmpmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmmmmm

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

def facts : List SFact := [Bracket.fact (7,9,2) true, Bracket.fact (6,9,8) true, Bracket.fact (6,9,3) true, Bracket.fact (1,6,8) false, Bracket.fact (7,8,9) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) false] ++ base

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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) false hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,9,8) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (1,6,8) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,6,8) false) :: tb14
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .hull 4, .central false, .hull 2, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨3, .hull 3, .central false, .hull 2, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht14 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨489, false, (673644154903/1000000000000)⟩, ⟨478, false, (89523378737/200000000000)⟩, ⟨149, false, (444943/1000000)⟩, ⟨148, false, (182409224523/250000000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨145, false, (444943/1000000)⟩, ⟨136, false, (154366546477/250000000000)⟩, ⟨135, false, (171685014079/200000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨347, false, (500009910047/1000000000000)⟩, ⟨134, false, (214551083747/250000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨124, false, (868504896909/1000000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨123, false, (65106738983/100000000000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨16, false, (10173276231/15625000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨36, false, (33676603669/62500000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨34, false, (12475949633/15625000000)⟩, ⟨24, false, (25228510061/40000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (112067382283/500000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (555057/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨34, true, (91521097253/250000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (673644154903/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((673644154903/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (89523378737/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((89523378737/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (444943/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((444943/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (182409224523/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((182409224523/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (362186402843/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((362186402843/1000000000000))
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
    cap_seed hs (3,1,6) false (154366546477/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((154366546477/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (171685014079/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((171685014079/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (809066029981/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((809066029981/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (500009910047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((500009910047/1000000000000))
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
    cap_seed hs (2,5,8) false (102738677113/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((102738677113/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875499/1000000))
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
    cap_seed hs (2,4,1) true (868504896909/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((868504896909/1000000000000))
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
    cap_seed hs (2,3,1) true (65106738983/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((65106738983/100000000000))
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
    cap_seed hs (0,1,6) false (10173276231/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((10173276231/15625000000))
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
    cap_seed hs (0,4,9) true (821924989909/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((821924989909/1000000000000))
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
    cap_seed hs (0,4,5) true (636531451313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((636531451313/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (33676603669/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((33676603669/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (317908317/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((317908317/488281250))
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
    cap_seed hs (0,3,4) true (12475949633/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12475949633/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (25228510061/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((25228510061/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (112067382283/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-112067382283/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (141652349687/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-141652349687/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (11116759797/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-11116759797/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,8) 6
def clause : Clause := [[(1,[458]), (-1,[456]), (-1,[568]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(-1,[35, 368]), (1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,6,8⟩
def clause : Clause := [[(-1,[345, 568]), (1,[356, 458]), (-1,[358, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,4,5,6,9⟩
def clause : Clause := [[(1,[458, 689]), (-1,[468, 589]), (-1,[489, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 2 4 5 6 8
def clause : Clause := [[(-1,[456, 28]), (-1,[568, 24]), (-1,[468, 25]), (1,[458, 26])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 4 5 6 8
def clause : Clause := [[(-1,[456, 38]), (-1,[568, 34]), (-1,[468, 35]), (1,[458, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(-1,[137, 259]), (1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 2 4 5 7
def clause : Clause := [[(-1,[245, 379]), (1,[457, 239]), (-1,[257, 349]), (-1,[247, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 4 5 7 8
def clause : Clause := [[(-1,[457, 389]), (1,[578, 349]), (-1,[478, 359]), (-1,[458, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(1,[356, 148]), (-1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 8 3 4 6 7
def clause : Clause := [[(-1,[346, 578]), (-1,[467, 358]), (1,[367, 458]), (-1,[347, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (1,[457, 16]), (-1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(-1,[34, 568]), (1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (-1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 3 4 5 7
def clause : Clause := [[(1,[345, 678]), (-1,[457, 368]), (-1,[357, 468]), (-1,[347, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (4,7,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (3,2,0,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (8,2,0,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,5,9,7,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(-1,[125, 267]), (1,[256, 127]), (-1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,2,1,6,8⟩
def clause : Clause := [[(-1,[123, 368]), (1,[236, 138]), (-1,[238, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,6,8,9⟩
def clause : Clause := [[(1,[236, 389]), (-1,[238, 369]), (-1,[239, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(-1,[24, 347]), (1,[34, 247]), (-1,[47, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 4 3 5 6 8
def clause : Clause := [[(1,[356, 248]), (-1,[568, 234]), (-1,[368, 245]), (-1,[358, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 5 0 1 6 7
def clause : Clause := [[(-1,[16, 257]), (-1,[167, 25]), (-1,[67, 125]), (1,[17, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 5 3 4 7 9
def clause : Clause := [[(-1,[347, 259]), (1,[479, 235]), (-1,[379, 245]), (-1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (-1,[467, 125]), (1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 4 2 5 6 8
def clause : Clause := [[(-1,[256, 348]), (-1,[568, 234]), (1,[268, 345]), (-1,[258, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(-1,[134, 568]), (1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 8 2 3 4 6
def clause : Clause := [[(-1,[234, 568]), (-1,[346, 258]), (-1,[246, 358]), (1,[236, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 4 0 5 6 8
def clause : Clause := [[(-1,[56, 348]), (-1,[568, 34]), (1,[68, 345]), (-1,[58, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 4 5 6 7 8
def clause : Clause := [[(-1,[567, 348]), (1,[678, 345]), (-1,[578, 346]), (-1,[568, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(-1,[257, 139]), (-1,[579, 123]), (1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 5 8 0 3 4 6
def clause : Clause := [[(-1,[34, 568]), (-1,[346, 58]), (-1,[46, 358]), (1,[36, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨3,2,5,6,8⟩
def clause : Clause := [[(-1,[235, 368]), (1,[236, 358]), (-1,[238, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,0,2,6,7⟩
def clause : Clause := [[(-1,[25, 567]), (-1,[56, 257]), (1,[57, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 1 2 4 7 8
def clause : Clause := [[(-1,[247, 138]), (-1,[478, 123]), (1,[278, 134]), (-1,[248, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 8 2 3 4 5
def clause : Clause := [[(-1,[234, 568]), (1,[345, 268]), (-1,[245, 368]), (-1,[235, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(-1,[245]), (1,[256]), (-1,[246]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(1,[135, 679]), (-1,[159, 367]), (-1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (-1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(-1,[346, 568]), (1,[356, 468]), (-1,[368, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨2,3,5,1,7⟩
def clause : Clause := [[(1,[235, 127]), (-1,[123, 257]), (-1,[237, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨3,2,5,7,9⟩
def clause : Clause := [[(-1,[235, 379]), (-1,[237, 359]), (1,[239, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (-1,[56, 368]), (1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 7 3 5 6 8
def clause : Clause := [[(1,[356, 78]), (-1,[568, 37]), (-1,[368, 57]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 4 9 2 3 5 1
def clause : Clause := [[(-1,[235, 149]), (1,[135, 249]), (-1,[125, 349]), (-1,[123, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 6 7 0 2 3 1
def clause : Clause := [[(-1,[23, 167]), (-1,[123, 67]), (1,[13, 267]), (-1,[12, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 7 9 3 1 6 8
def clause : Clause := [[(1,[136, 789]), (-1,[168, 379]), (-1,[368, 179]), (-1,[138, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,2,0,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,2,0,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,7,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hO := p.occupied_ear 3 0 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 64, 55], ⟨236, false, (447443/1000000)⟩⟩, ⟨.polynomial 1, [5, 40, 34], ⟨456, false, (176187/1000000)⟩⟩, ⟨.polynomial 2, [88, 67, 85, 71, 32], ⟨123, true, (122983/1000000)⟩⟩, ⟨.polynomial 3, [81, 50, 80, 53, 29], ⟨358, true, (22483/200000)⟩⟩, ⟨.polynomial 4, [1, 57, 71, 60, 24], ⟨138, true, (59973/500000)⟩⟩, ⟨.polynomial 5, [90, 42, 79, 68, 29], ⟨247, true, (2091/20000)⟩⟩, ⟨.polynomial 6, [71, 61, 70, 62, 26], ⟨146, true, (91691/500000)⟩⟩, ⟨.polynomial 7, [63, 49, 60, 51, 10], ⟨345, true, (70857/250000)⟩⟩]
def state0 : List Endpoint := [⟨345, true, (70857/250000)⟩, ⟨146, true, (91691/500000)⟩, ⟨247, true, (2091/20000)⟩, ⟨138, true, (59973/500000)⟩, ⟨358, true, (22483/200000)⟩, ⟨123, true, (122983/1000000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 42, 70, 49, 13], ⟨259, true, (134289/1000000)⟩⟩, ⟨.polynomial 9, [60, 51, 5, 53, 20], ⟨158, true, (96281/250000)⟩⟩, ⟨.polynomial 10, [2, 44, 61, 51, 15], ⟨359, true, (175419/1000000)⟩⟩, ⟨.polynomial 11, [3, 44, 7, 54, 15], ⟨356, true, (50821/500000)⟩⟩, ⟨.polynomial 12, [54, 46, 53, 2, 17], ⟨589, true, (34703/250000)⟩⟩, ⟨.polynomial 13, [69, 47, 61, 57, 20], ⟨149, true, (4849/40000)⟩⟩, ⟨.polynomial 14, [70, 45, 63, 7, 20], ⟨147, true, (132147/1000000)⟩⟩, ⟨.polynomial 15, [79, 3, 76, 70, 13], ⟨236, true, (200921/1000000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (200921/1000000)⟩, ⟨147, true, (132147/1000000)⟩, ⟨149, true, (4849/40000)⟩, ⟨589, true, (34703/250000)⟩, ⟨356, true, (50821/500000)⟩, ⟨359, true, (175419/1000000)⟩, ⟨158, true, (96281/250000)⟩, ⟨259, true, (134289/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 49, 77, 55, 14], ⟨268, true, (196359/1000000)⟩⟩, ⟨.polynomial 17, [56, 4, 53, 50, 21], ⟨689, true, (107283/1000000)⟩⟩, ⟨.polynomial 18, [61, 99, 51, 103, 57, 102, 22], ⟨26, true, (115333/1000000)⟩⟩, ⟨.polynomial 19, [62, 96, 52, 98, 58, 97, 23], ⟨36, true, (130621/500000)⟩⟩, ⟨.polynomial 20, [99, 80, 74, 104, 94, 88, 36], ⟨37, true, (172313/1000000)⟩⟩, ⟨.polynomial 21, [96, 81, 6, 105, 95, 83, 37], ⟨17, true, (26169/200000)⟩⟩, ⟨.polynomial 22, [71, 13, 68, 84, 70, 82, 41], ⟨179, true, (96691/1000000)⟩⟩, ⟨.polynomial 23, [67, 69, 57, 77, 64, 72, 25], ⟨357, true, (107361/1000000)⟩⟩]
def state2 : List Endpoint := [⟨357, true, (107361/1000000)⟩, ⟨179, true, (96691/1000000)⟩, ⟨17, true, (26169/200000)⟩, ⟨37, true, (172313/1000000)⟩, ⟨36, true, (130621/500000)⟩, ⟨26, true, (115333/1000000)⟩, ⟨689, true, (107283/1000000)⟩, ⟨268, true, (196359/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 70, 84, 76, 18, 13, 41], ⟨457, true, (94007/1000000)⟩⟩, ⟨.polynomial 25, [0, 70, 62, 14, 67, 71, 33], ⟨578, true, (12921/125000)⟩⟩, ⟨.polynomial 26, [59, 82, 73, 70, 22, 19, 29], ⟨356, true, (67383/500000)⟩⟩, ⟨.polynomial 27, [74, 13, 9, 83, 72, 20, 30], ⟨369, true, (35217/250000)⟩⟩, ⟨.polynomial 28, [114, 71, 106, 92, 112, 83, 47], ⟨46, true, (103243/1000000)⟩⟩, ⟨.polynomial 29, [84, 3, 69, 25, 83, 62, 33], ⟨367, true, (127047/1000000)⟩⟩, ⟨.polynomial 30, [106, 61, 103, 23, 104, 65, 51], ⟨457, true, (4903/50000)⟩⟩, ⟨.polynomial 31, [23, 62, 75, 1, 82, 71, 41], ⟨567, true, (111917/1000000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (111917/1000000)⟩, ⟨457, true, (4903/50000)⟩, ⟨367, true, (127047/1000000)⟩, ⟨46, true, (103243/1000000)⟩, ⟨369, true, (35217/250000)⟩, ⟨356, true, (67383/500000)⟩, ⟨578, true, (12921/125000)⟩, ⟨457, true, (94007/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [111, 65, 108, 79, 110, 71, 43], ⟨68, true, (252053/1000000)⟩⟩, ⟨.polynomial 33, [77, 80, 84, 72, 89, 66, 44], ⟨168, true, (36431/125000)⟩⟩, ⟨.polynomial 34, [3, 81, 10, 73, 88, 67, 45], ⟨678, true, (50731/500000)⟩⟩, ⟨.polynomial 35, [27, 12, 79, 81, 91, 67, 42], ⟨479, true, (122457/1000000)⟩⟩, ⟨.polynomial 36, [16, 7, 91], ⟨34, true, (91497/200000)⟩⟩, ⟨.polynomial 37, [16, 107, 83], ⟨39, true, (358313/1000000)⟩⟩, ⟨.polynomial 38, [112, 16, 23], ⟨14, true, (44499/125000)⟩⟩, ⟨.polynomial 39, [10, 6, 78], ⟨48, true, (56037/125000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (56037/125000)⟩, ⟨14, true, (44499/125000)⟩, ⟨39, true, (358313/1000000)⟩, ⟨34, true, (91497/200000)⟩, ⟨479, true, (122457/1000000)⟩, ⟨678, true, (50731/500000)⟩, ⟨168, true, (36431/125000)⟩, ⟨68, true, (252053/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨48, true, (56037/125000)⟩, ⟨14, true, (44499/125000)⟩, ⟨39, true, (358313/1000000)⟩, ⟨34, true, (91497/200000)⟩, ⟨479, true, (122457/1000000)⟩, ⟨678, true, (50731/500000)⟩, ⟨168, true, (36431/125000)⟩, ⟨567, true, (111917/1000000)⟩, ⟨367, true, (127047/1000000)⟩, ⟨46, true, (103243/1000000)⟩, ⟨369, true, (35217/250000)⟩, ⟨356, true, (67383/500000)⟩, ⟨179, true, (96691/1000000)⟩, ⟨37, true, (172313/1000000)⟩, ⟨26, true, (115333/1000000)⟩, ⟨268, true, (196359/1000000)⟩, ⟨236, true, (200921/1000000)⟩, ⟨359, true, (175419/1000000)⟩, ⟨259, true, (134289/1000000)⟩, ⟨146, true, (91691/500000)⟩, ⟨247, true, (2091/20000)⟩, ⟨138, true, (59973/500000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨489, false, (673644154903/1000000000000)⟩, ⟨478, false, (89523378737/200000000000)⟩, ⟨148, false, (182409224523/250000000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨347, false, (500009910047/1000000000000)⟩, ⟨134, false, (214551083747/250000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨124, false, (868504896909/1000000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨123, false, (65106738983/100000000000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨34, false, (12475949633/15625000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (555057/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 17, 19, 21, 23, 24, 29, 31, 33, 34, 35, 38, 39, 40, 41, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68, 69, 71, 73, 74, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 91, 93, 95, 96, 97, 98, 99, 100, 102, 104, 105, 107, 111, 112, 113, 114, 117, 118, 120, 121, 122, 123, 124, 125, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [16, 70, 63], ⟨234, true, (386921/1000000)⟩⟩, ⟨.polynomial 41, [71, 16, 53], ⟨248, true, (382359/1000000)⟩⟩, ⟨.polynomial 42, [22, 67, 6], ⟨249, true, (320007/1000000)⟩⟩, ⟨.polynomial 43, [71, 69, 10], ⟨256, true, (297917/1000000)⟩⟩, ⟨.polynomial 44, [67, 15, 59], ⟨345, true, (160383/500000)⟩⟩, ⟨.polynomial 45, [68, 13, 58], ⟨347, true, (313047/1000000)⟩⟩, ⟨.polynomial 46, [69, 16, 57], ⟨349, true, (81717/250000)⟩⟩, ⟨.polynomial 47, [67, 65, 19], ⟨139, true, (282691/1000000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (282691/1000000)⟩, ⟨349, true, (81717/250000)⟩, ⟨347, true, (313047/1000000)⟩, ⟨345, true, (160383/500000)⟩, ⟨256, true, (297917/1000000)⟩, ⟨249, true, (320007/1000000)⟩, ⟨248, true, (382359/1000000)⟩, ⟨234, true, (386921/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [27, 60, 14], ⟨148, true, (56783/100000)⟩⟩, ⟨.polynomial 49, [62, 61, 14], ⟨478, true, (143731/500000)⟩⟩, ⟨.polynomial 50, [4, 50], ⟨247, true, (14901/125000)⟩⟩, ⟨.polynomial 51, [10, 40], ⟨237, true, (98903/500000)⟩⟩, ⟨.polynomial 52, [10, 37], ⟨278, true, (13441/62500)⟩⟩, ⟨.polynomial 53, [14, 57], ⟨15, true, (67243/500000)⟩⟩, ⟨.polynomial 54, [9, 43], ⟨457, true, (32797/200000)⟩⟩, ⟨.polynomial 55, [9, 46], ⟨357, true, (177173/1000000)⟩⟩]
def state6 : List Endpoint := [⟨357, true, (177173/1000000)⟩, ⟨457, true, (32797/200000)⟩, ⟨15, true, (67243/500000)⟩, ⟨278, true, (13441/62500)⟩, ⟨237, true, (98903/500000)⟩, ⟨247, true, (14901/125000)⟩, ⟨478, true, (143731/500000)⟩, ⟨148, true, (56783/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [6, 43], ⟨578, true, (185687/1000000)⟩⟩, ⟨.polynomial 57, [16], ⟨123, true, (386921/1000000)⟩⟩, ⟨.polynomial 58, [82], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 59, [14], ⟨135, false, (339617/500000)⟩⟩, ⟨.polynomial 60, [], ⟨23, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [65, 6, 96, 97, 35, 91, 17], ⟨267, true, (32173/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 85, 92, 38, 103, 35, 98], ⟨67, true, (26161/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [63, 86, 93, 39, 61, 58], ⟨126, false, (709071/1000000)⟩⟩]
def state7 : List Endpoint := [⟨126, false, (709071/1000000)⟩, ⟨67, true, (26161/250000)⟩, ⟨267, true, (32173/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (339617/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (386921/1000000)⟩, ⟨578, true, (185687/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [64, 87, 94, 40, 61, 57], ⟨269, false, (728113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [65, 88, 95, 41, 7, 55], ⟨136, false, (549401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [66, 89, 96, 42, 23, 19], ⟨469, true, (23743/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [67, 90, 97, 43, 96, 88, 83], ⟨156, true, (23503/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [68, 91, 98, 44, 46, 45, 82], ⟨569, true, (55581/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [68, 13, 97, 17, 112, 107], ⟨57, true, (111731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [69, 14, 98, 18, 109, 32, 104], ⟨79, true, (5041/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [70, 15, 99, 19, 100, 92], ⟨157, true, (155387/1000000)⟩⟩]
def state8 : List Endpoint := [⟨157, true, (155387/1000000)⟩, ⟨79, true, (5041/40000)⟩, ⟨57, true, (111731/1000000)⟩, ⟨569, true, (55581/500000)⟩, ⟨156, true, (23503/100000)⟩, ⟨469, true, (23743/250000)⟩, ⟨136, false, (549401/1000000)⟩, ⟨269, false, (728113/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [71, 16, 100, 20, 99, 24, 82], ⟨179, true, (29153/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [70, 91, 98, 21, 29, 44, 4], ⟨567, true, (137347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [70, 19, 102, 23, 116, 35, 20], ⟨17, true, (69597/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [71, 20, 103, 24, 106, 104], ⟨127, true, (37293/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,8, false⟩, [12, 84, 14, 0, 108, 57, 95], ⟨378, true, (9789/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [68, 92, 48, 100, 76, 73], ⟨256, false, (557063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [69, 93, 49, 101, 20, 109, 107], ⟨126, true, (213269/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 7, 99, 23, 124, 122, 121], ⟨27, true, (2093/20000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (2093/20000)⟩, ⟨126, true, (213269/500000)⟩, ⟨256, false, (557063/1000000)⟩, ⟨378, true, (9789/100000)⟩, ⟨127, true, (37293/250000)⟩, ⟨17, true, (69597/500000)⟩, ⟨567, true, (137347/1000000)⟩, ⟨179, true, (29153/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 6,8, true⟩, [20, 8, 100, 24, 99, 89, 46], ⟨678, true, (144763/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [68, 90, 93, 96, 125, 124, 121], ⟨26, true, (68347/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [69, 91, 94, 97, 45, 120, 119], ⟨36, true, (306071/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [70, 92, 95, 98, 107, 104, 64], ⟨136, true, (379273/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [71, 93, 96, 99, 38, 28, 7], ⟨367, true, (86747/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [72, 94, 97, 100, 38, 62, 102], ⟨369, true, (87107/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [72, 52, 98, 65, 45, 28, 118], ⟨236, true, (247867/1000000)⟩⟩, ⟨.polynomial 61, [4, 56, 110], ⟨34, true, (251157/500000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (251157/500000)⟩, ⟨236, true, (247867/1000000)⟩, ⟨369, true, (87107/500000)⟩, ⟨367, true, (86747/500000)⟩, ⟨136, true, (379273/1000000)⟩, ⟨36, true, (306071/1000000)⟩, ⟨26, true, (68347/500000)⟩, ⟨678, true, (144763/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨34, true, (251157/500000)⟩, ⟨236, true, (247867/1000000)⟩, ⟨369, true, (87107/500000)⟩, ⟨367, true, (86747/500000)⟩, ⟨136, true, (379273/1000000)⟩, ⟨36, true, (306071/1000000)⟩, ⟨26, true, (68347/500000)⟩, ⟨678, true, (144763/1000000)⟩, ⟨27, true, (2093/20000)⟩, ⟨126, true, (213269/500000)⟩, ⟨256, false, (557063/1000000)⟩, ⟨17, true, (69597/500000)⟩, ⟨567, true, (137347/1000000)⟩, ⟨179, true, (29153/250000)⟩, ⟨79, true, (5041/40000)⟩, ⟨57, true, (111731/1000000)⟩, ⟨156, true, (23503/100000)⟩, ⟨469, true, (23743/250000)⟩, ⟨136, false, (549401/1000000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨67, true, (26161/250000)⟩, ⟨267, true, (32173/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (339617/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (386921/1000000)⟩, ⟨578, true, (185687/1000000)⟩, ⟨357, true, (177173/1000000)⟩, ⟨457, true, (32797/200000)⟩, ⟨15, true, (67243/500000)⟩, ⟨278, true, (13441/62500)⟩, ⟨237, true, (98903/500000)⟩, ⟨247, true, (14901/125000)⟩, ⟨148, true, (56783/100000)⟩, ⟨345, true, (160383/500000)⟩, ⟨48, true, (56037/125000)⟩, ⟨168, true, (36431/125000)⟩, ⟨356, true, (67383/500000)⟩, ⟨37, true, (172313/1000000)⟩, ⟨146, true, (91691/500000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨489, false, (673644154903/1000000000000)⟩, ⟨478, false, (89523378737/200000000000)⟩, ⟨148, false, (182409224523/250000000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨347, false, (500009910047/1000000000000)⟩, ⟨134, false, (214551083747/250000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨34, false, (12475949633/15625000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (141652349687/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 43, 48, 54, 59, 61, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 120, 121, 124, 125, 126, 127, 130, 131, 132, 133] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [39, 14, 72], ⟨39, true, (195669/500000)⟩⟩, ⟨.polynomial 63, [86, 16, 30], ⟨45, true, (92179/250000)⟩⟩, ⟨.polynomial 64, [13, 23, 67], ⟨16, true, (168419/500000)⟩⟩, ⟨.polynomial 0, [4, 85, 80], ⟨234, true, (433867/1000000)⟩⟩, ⟨.polynomial 65, [36, 84, 32], ⟨235, true, (467979/1000000)⟩⟩, ⟨.polynomial 66, [37, 84, 77], ⟨239, true, (191903/500000)⟩⟩, ⟨.polynomial 67, [39, 86, 35], ⟨245, true, (376193/1000000)⟩⟩, ⟨.polynomial 68, [87, 29, 19], ⟨256, true, (359039/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (359039/1000000)⟩, ⟨245, true, (376193/1000000)⟩, ⟨239, true, (191903/500000)⟩, ⟨235, true, (467979/1000000)⟩, ⟨234, true, (433867/1000000)⟩, ⟨16, true, (168419/500000)⟩, ⟨45, true, (92179/250000)⟩, ⟨39, true, (195669/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 69, [88, 39, 35], ⟨258, true, (493743/1000000)⟩⟩, ⟨.polynomial 70, [86, 12, 78], ⟨347, true, (179747/500000)⟩⟩, ⟨.polynomial 71, [87, 12, 27], ⟨349, true, (181093/500000)⟩⟩, ⟨.polynomial 72, [85, 83, 24], ⟨139, true, (75653/250000)⟩⟩, ⟨.polynomial 73, [81, 80, 19], ⟨478, true, (330763/1000000)⟩⟩, ⟨.polynomial 74, [94, 35, 93, 22, 23], ⟨127, true, (7759/50000)⟩⟩, ⟨.polynomial 75, [10, 88, 40, 4, 63], ⟨237, true, (104547/500000)⟩⟩, ⟨.polynomial 76, [41, 88, 98, 19, 57], ⟨138, true, (159251/1000000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (159251/1000000)⟩, ⟨237, true, (104547/500000)⟩, ⟨127, true, (7759/50000)⟩, ⟨478, true, (330763/1000000)⟩, ⟨139, true, (75653/250000)⟩, ⟨349, true, (181093/500000)⟩, ⟨347, true, (179747/500000)⟩, ⟨258, true, (493743/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 77, [99, 18, 10, 89, 58], ⟨389, true, (115983/1000000)⟩⟩, ⟨.polynomial 78, [92, 90, 55, 1, 35], ⟨358, true, (133153/1000000)⟩⟩, ⟨.polynomial 79, [109, 8, 103, 14, 82], ⟨247, true, (130709/1000000)⟩⟩, ⟨.polynomial 80, [17, 86, 49, 89, 44], ⟨59, true, (152933/1000000)⟩⟩, ⟨.polynomial 8, [13, 87, 101, 90, 45], ⟨259, true, (224803/1000000)⟩⟩, ⟨.polynomial 10, [56, 88, 96, 91, 46], ⟨359, true, (133209/500000)⟩⟩, ⟨.polynomial 81, [111, 10, 106, 48, 84], ⟨129, true, (98493/1000000)⟩⟩, ⟨.polynomial 13, [101, 90, 11, 94, 47], ⟨149, true, (15813/100000)⟩⟩]
def state13 : List Endpoint := [⟨149, true, (15813/100000)⟩, ⟨129, true, (98493/1000000)⟩, ⟨359, true, (133209/500000)⟩, ⟨259, true, (224803/1000000)⟩, ⟨59, true, (152933/1000000)⟩, ⟨247, true, (130709/1000000)⟩, ⟨358, true, (133153/1000000)⟩, ⟨389, true, (115983/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [106, 62, 16, 101, 66], ⟨456, true, (25659/250000)⟩⟩, ⟨.polynomial 82, [91, 21, 98, 18, 7, 107, 78], ⟨356, true, (27701/200000)⟩⟩, ⟨.polynomial 20, [26, 106, 16, 116, 111, 21, 80], ⟨37, true, (4847/20000)⟩⟩, ⟨.polynomial 83, [0, 6, 99, 117, 26, 107, 83], ⟨79, true, (143803/1000000)⟩⟩, ⟨.polynomial 84, [113, 19, 15, 118, 64, 108, 82], ⟨78, true, (230183/1000000)⟩⟩, ⟨.polynomial 85, [26, 109, 94, 119, 50, 110, 39], ⟨17, true, (77123/500000)⟩⟩, ⟨.polynomial 86, [20, 9, 102, 23, 19, 110, 86], ⟨479, true, (100041/500000)⟩⟩, ⟨.polynomial 87, [71, 111, 96, 24, 100, 112, 41], ⟨147, true, (154101/1000000)⟩⟩]
def state14 : List Endpoint := [⟨147, true, (154101/1000000)⟩, ⟨479, true, (100041/500000)⟩, ⟨17, true, (77123/500000)⟩, ⟨78, true, (230183/1000000)⟩, ⟨79, true, (143803/1000000)⟩, ⟨37, true, (4847/20000)⟩, ⟨356, true, (27701/200000)⟩, ⟨456, true, (25659/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨147, true, (154101/1000000)⟩, ⟨479, true, (100041/500000)⟩, ⟨17, true, (77123/500000)⟩, ⟨78, true, (230183/1000000)⟩, ⟨79, true, (143803/1000000)⟩, ⟨37, true, (4847/20000)⟩, ⟨356, true, (27701/200000)⟩, ⟨456, true, (25659/250000)⟩, ⟨149, true, (15813/100000)⟩, ⟨129, true, (98493/1000000)⟩, ⟨359, true, (133209/500000)⟩, ⟨259, true, (224803/1000000)⟩, ⟨59, true, (152933/1000000)⟩, ⟨247, true, (130709/1000000)⟩, ⟨358, true, (133153/1000000)⟩, ⟨389, true, (115983/1000000)⟩, ⟨138, true, (159251/1000000)⟩, ⟨237, true, (104547/500000)⟩, ⟨127, true, (7759/50000)⟩, ⟨139, true, (75653/250000)⟩, ⟨347, true, (179747/500000)⟩, ⟨258, true, (493743/1000000)⟩, ⟨256, true, (359039/1000000)⟩, ⟨235, true, (467979/1000000)⟩, ⟨234, true, (433867/1000000)⟩, ⟨45, true, (92179/250000)⟩, ⟨34, true, (251157/500000)⟩, ⟨136, true, (379273/1000000)⟩, ⟨36, true, (306071/1000000)⟩, ⟨26, true, (68347/500000)⟩, ⟨27, true, (2093/20000)⟩, ⟨57, true, (111731/1000000)⟩, ⟨156, true, (23503/100000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (339617/500000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (185687/1000000)⟩, ⟨357, true, (177173/1000000)⟩, ⟨457, true, (32797/200000)⟩, ⟨148, true, (56783/100000)⟩, ⟨168, true, (36431/125000)⟩, ⟨146, true, (91691/500000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨489, false, (673644154903/1000000000000)⟩, ⟨478, false, (89523378737/200000000000)⟩, ⟨148, false, (182409224523/250000000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨347, false, (500009910047/1000000000000)⟩, ⟨134, false, (214551083747/250000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 27, 28, 30, 32, 36, 37, 38, 40, 47, 48, 51, 52, 55, 56, 57, 59, 60, 61, 66, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 88, [69, 13, 8, 80, 72, 18, 37], ⟨279, true, (67473/500000)⟩⟩, ⟨.polynomial 89, [23, 78, 69, 25, 22, 79, 54], ⟨268, true, (269489/1000000)⟩⟩, ⟨.polynomial 90, [71, 80, 10, 8, 74, 29, 39], ⟨369, true, (53777/250000)⟩⟩, ⟨.polynomial 28, [95, 10, 90, 85, 93, 81, 62], ⟨46, true, (104443/1000000)⟩⟩, ⟨.polynomial 91, [73, 82, 23, 11, 14, 47, 40], ⟨469, true, (32597/250000)⟩⟩, ⟨.polynomial 92, [97, 45, 28, 90, 95, 25, 71], ⟨247, true, (141361/1000000)⟩⟩, ⟨.polynomial 93, [85, 74, 22, 13, 83, 38, 54], ⟨356, true, (8801/62500)⟩⟩, ⟨.polynomial 94, [31, 75, 85, 28, 89, 21, 56], ⟨236, true, (34047/125000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (34047/125000)⟩, ⟨356, true, (8801/62500)⟩, ⟨247, true, (141361/1000000)⟩, ⟨469, true, (32597/250000)⟩, ⟨46, true, (104443/1000000)⟩, ⟨369, true, (53777/250000)⟩, ⟨268, true, (269489/1000000)⟩, ⟨279, true, (67473/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [86, 46, 79, 22, 28, 76, 57], ⟨367, true, (87089/500000)⟩⟩, ⟨.polynomial 32, [35, 77, 34, 83, 96, 79, 62], ⟨68, true, (299377/1000000)⟩⟩, ⟨.polynomial 34, [50, 84, 49, 80, 30, 78, 63], ⟨678, true, (2293/15625)⟩⟩, ⟨.polynomial 36, [39, 7, 89], ⟨34, true, (251757/500000)⟩⟩, ⟨.polynomial 37, [17, 16, 85], ⟨39, true, (479153/1000000)⟩⟩, ⟨.polynomial 39, [9, 3, 83], ⟨48, true, (24841/50000)⟩⟩, ⟨.polynomial 40, [6, 96, 92], ⟨234, true, (57297/125000)⟩⟩, ⟨.polynomial 95, [32, 95, 54], ⟨235, true, (479267/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (479267/1000000)⟩, ⟨234, true, (57297/125000)⟩, ⟨48, true, (24841/50000)⟩, ⟨39, true, (479153/1000000)⟩, ⟨34, true, (251757/500000)⟩, ⟨678, true, (2293/15625)⟩, ⟨68, true, (299377/1000000)⟩, ⟨367, true, (87089/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 96, [10, 96, 56], ⟨245, true, (199173/500000)⟩⟩, ⟨.polynomial 41, [99, 15, 87], ⟨248, true, (455489/1000000)⟩⟩, ⟨.polynomial 42, [12, 17, 19], ⟨249, true, (476389/1000000)⟩⟩, ⟨.polynomial 44, [97, 12, 26], ⟨345, true, (84113/250000)⟩⟩, ⟨.polynomial 45, [98, 11, 91], ⟨347, true, (180089/500000)⟩⟩, ⟨.polynomial 46, [99, 18, 16], ⟨349, true, (13703/31250)⟩⟩, ⟨.polynomial 49, [93, 92, 11], ⟨478, true, (20797/62500)⟩⟩, ⟨.polynomial 51, [8, 74], ⟨237, true, (7323/31250)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (7323/31250)⟩, ⟨478, true, (20797/62500)⟩, ⟨349, true, (13703/31250)⟩, ⟨347, true, (180089/500000)⟩, ⟨345, true, (84113/250000)⟩, ⟨249, true, (476389/1000000)⟩, ⟨248, true, (455489/1000000)⟩, ⟨245, true, (199173/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [6, 71], ⟨278, true, (64047/250000)⟩⟩, ⟨.polynomial 54, [5, 76], ⟨457, true, (43001/250000)⟩⟩, ⟨.polynomial 55, [5, 79], ⟨357, true, (203847/1000000)⟩⟩, ⟨.polynomial 56, [4, 76], ⟨578, true, (214943/1000000)⟩⟩, ⟨.polynomial 57, [13], ⟨123, true, (57297/125000)⟩⟩, ⟨.polynomial 59, [9], ⟨135, false, (165887/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [94, 4, 61, 115, 59, 112, 52], ⟨267, true, (35919/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [91, 109, 113, 23, 61, 36, 116], ⟨67, true, (116637/1000000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (116637/1000000)⟩, ⟨267, true, (35919/250000)⟩, ⟨135, false, (165887/250000)⟩, ⟨123, true, (57297/125000)⟩, ⟨578, true, (214943/1000000)⟩, ⟨357, true, (203847/1000000)⟩, ⟨457, true, (43001/250000)⟩, ⟨278, true, (64047/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨67, true, (116637/1000000)⟩, ⟨267, true, (35919/250000)⟩, ⟨135, false, (165887/250000)⟩, ⟨123, true, (57297/125000)⟩, ⟨578, true, (214943/1000000)⟩, ⟨357, true, (203847/1000000)⟩, ⟨278, true, (64047/250000)⟩, ⟨237, true, (7323/31250)⟩, ⟨349, true, (13703/31250)⟩, ⟨347, true, (180089/500000)⟩, ⟨345, true, (84113/250000)⟩, ⟨249, true, (476389/1000000)⟩, ⟨245, true, (199173/500000)⟩, ⟨235, true, (479267/1000000)⟩, ⟨234, true, (57297/125000)⟩, ⟨48, true, (24841/50000)⟩, ⟨39, true, (479153/1000000)⟩, ⟨34, true, (251757/500000)⟩, ⟨367, true, (87089/500000)⟩, ⟨236, true, (34047/125000)⟩, ⟨356, true, (8801/62500)⟩, ⟨247, true, (141361/1000000)⟩, ⟨46, true, (104443/1000000)⟩, ⟨279, true, (67473/500000)⟩, ⟨147, true, (154101/1000000)⟩, ⟨17, true, (77123/500000)⟩, ⟨78, true, (230183/1000000)⟩, ⟨37, true, (4847/20000)⟩, ⟨149, true, (15813/100000)⟩, ⟨129, true, (98493/1000000)⟩, ⟨359, true, (133209/500000)⟩, ⟨259, true, (224803/1000000)⟩, ⟨59, true, (152933/1000000)⟩, ⟨389, true, (115983/1000000)⟩, ⟨138, true, (159251/1000000)⟩, ⟨139, true, (75653/250000)⟩, ⟨256, true, (359039/1000000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨148, true, (56783/100000)⟩, ⟨168, true, (36431/125000)⟩, ⟨146, true, (91691/500000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨489, false, (673644154903/1000000000000)⟩, ⟨478, false, (89523378737/200000000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨134, false, (214551083747/250000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2791592001/5000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 31, 32, 34, 35, 37, 40, 41, 42, 43, 44, 47, 48, 51, 54, 65, 66, 67, 69, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [58, 76, 80, 19, 3, 50], ⟨136, false, (53891/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [59, 77, 81, 20, 13, 11], ⟨456, true, (2697/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [60, 78, 82, 21, 13, 10], ⟨469, true, (1679/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [61, 79, 83, 22, 34, 33, 73], ⟨569, true, (137811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [61, 9, 82, 11, 92, 89], ⟨57, true, (11809/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [62, 10, 83, 12, 91, 21, 37], ⟨79, true, (79933/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [63, 11, 84, 13, 9, 85], ⟨127, true, (85533/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [64, 12, 85, 14, 86, 81], ⟨157, true, (33673/200000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (33673/200000)⟩, ⟨127, true, (85533/500000)⟩, ⟨79, true, (79933/500000)⟩, ⟨57, true, (11809/100000)⟩, ⟨569, true, (137811/1000000)⟩, ⟨469, true, (1679/12500)⟩, ⟨456, true, (2697/25000)⟩, ⟨136, false, (53891/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [65, 13, 86, 15, 37, 43, 75], ⟨179, true, (12059/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [65, 80, 32, 16, 21, 19, 79], ⟨457, true, (87491/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [66, 81, 33, 17, 46, 30, 6], ⟨567, true, (165891/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [63, 15, 17, 89, 69, 62, 86], ⟨347, false, (246101/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,8, false⟩, [50, 77, 13, 5, 93, 46, 84], ⟨378, true, (13303/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [64, 11, 33, 89, 103, 102, 101], ⟨26, true, (68901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [65, 12, 34, 90, 71, 69], ⟨256, false, (138889/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [65, 39, 88, 24, 29, 18], ⟨237, true, (242047/1000000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (242047/1000000)⟩, ⟨256, false, (138889/250000)⟩, ⟨26, true, (68901/500000)⟩, ⟨378, true, (13303/125000)⟩, ⟨347, false, (246101/500000)⟩, ⟨567, true, (165891/1000000)⟩, ⟨457, true, (87491/500000)⟩, ⟨179, true, (12059/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 8, 89, 21, 106, 104, 103], ⟨27, true, (4197/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 6,8, true⟩, [19, 9, 90, 22, 89, 83, 59], ⟨678, true, (38491/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 83, 36, 91, 48, 85, 14], ⟨579, true, (130659/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [67, 85, 87, 17, 36, 104, 103], ⟨36, true, (31789/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [68, 86, 88, 18, 34, 33, 101], ⟨236, true, (143001/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [69, 87, 89, 19, 98, 95, 55], ⟨136, true, (398393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [70, 88, 90, 20, 31, 27, 9], ⟨367, true, (196597/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [71, 89, 91, 21, 31, 53, 56], ⟨369, true, (237423/1000000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (237423/1000000)⟩, ⟨367, true, (196597/1000000)⟩, ⟨136, true, (398393/1000000)⟩, ⟨236, true, (143001/500000)⟩, ⟨36, true, (31789/100000)⟩, ⟨579, true, (130659/1000000)⟩, ⟨678, true, (38491/250000)⟩, ⟨27, true, (4197/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 61, [4, 46, 100], ⟨34, true, (515333/1000000)⟩⟩, ⟨.polynomial 97, [52, 20, 30], ⟨35, true, (564287/1000000)⟩⟩, ⟨.polynomial 62, [53, 20, 97], ⟨39, true, (30951/62500)⟩⟩, ⟨.polynomial 98, [22, 27, 16], ⟨56, true, (200309/500000)⟩⟩, ⟨.polynomial 99, [23, 54, 32], ⟨58, true, (35201/62500)⟩⟩, ⟨.polynomial 64, [54, 29, 94], ⟨16, true, (363883/1000000)⟩⟩, ⟨.polynomial 0, [9, 110, 106], ⟨234, true, (236001/500000)⟩⟩, ⟨.polynomial 65, [15, 109, 36], ⟨235, true, (269447/500000)⟩⟩]
def state22 : List Endpoint := [⟨235, true, (269447/500000)⟩, ⟨234, true, (236001/500000)⟩, ⟨16, true, (363883/1000000)⟩, ⟨58, true, (35201/62500)⟩, ⟨56, true, (200309/500000)⟩, ⟨39, true, (30951/62500)⟩, ⟨35, true, (564287/1000000)⟩, ⟨34, true, (515333/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨235, true, (269447/500000)⟩, ⟨234, true, (236001/500000)⟩, ⟨16, true, (363883/1000000)⟩, ⟨58, true, (35201/62500)⟩, ⟨56, true, (200309/500000)⟩, ⟨39, true, (30951/62500)⟩, ⟨35, true, (564287/1000000)⟩, ⟨34, true, (515333/1000000)⟩, ⟨369, true, (237423/1000000)⟩, ⟨367, true, (196597/1000000)⟩, ⟨136, true, (398393/1000000)⟩, ⟨579, true, (130659/1000000)⟩, ⟨678, true, (38491/250000)⟩, ⟨27, true, (4197/40000)⟩, ⟨237, true, (242047/1000000)⟩, ⟨256, false, (138889/250000)⟩, ⟨26, true, (68901/500000)⟩, ⟨347, false, (246101/500000)⟩, ⟨567, true, (165891/1000000)⟩, ⟨457, true, (87491/500000)⟩, ⟨179, true, (12059/100000)⟩, ⟨469, true, (1679/12500)⟩, ⟨456, true, (2697/25000)⟩, ⟨136, false, (53891/100000)⟩, ⟨67, true, (116637/1000000)⟩, ⟨267, true, (35919/250000)⟩, ⟨135, false, (165887/250000)⟩, ⟨123, true, (57297/125000)⟩, ⟨578, true, (214943/1000000)⟩, ⟨357, true, (203847/1000000)⟩, ⟨278, true, (64047/250000)⟩, ⟨48, true, (24841/50000)⟩, ⟨356, true, (8801/62500)⟩, ⟨247, true, (141361/1000000)⟩, ⟨279, true, (67473/500000)⟩, ⟨149, true, (15813/100000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨148, true, (56783/100000)⟩, ⟨146, true, (91691/500000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨489, false, (673644154903/1000000000000)⟩, ⟨478, false, (89523378737/200000000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨134, false, (214551083747/250000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 47, 52, 53, 55, 60, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [14, 34, 69], ⟨239, true, (469993/1000000)⟩⟩, ⟨.polynomial 67, [34, 77, 20], ⟨245, true, (409343/1000000)⟩⟩, ⟨.polynomial 68, [78, 27, 20], ⟨256, true, (402567/1000000)⟩⟩, ⟨.polynomial 69, [79, 33, 31], ⟨258, true, (564131/1000000)⟩⟩, ⟨.polynomial 100, [78, 36, 26], ⟨345, true, (5339/15625)⟩⟩, ⟨.polynomial 70, [79, 14, 72], ⟨347, true, (382597/1000000)⟩⟩, ⟨.polynomial 71, [80, 14, 27], ⟨349, true, (464743/1000000)⟩⟩, ⟨.polynomial 72, [78, 76, 27], ⟨139, true, (30659/100000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (30659/100000)⟩, ⟨349, true, (464743/1000000)⟩, ⟨347, true, (382597/1000000)⟩, ⟨345, true, (5339/15625)⟩, ⟨258, true, (564131/1000000)⟩, ⟨256, true, (402567/1000000)⟩, ⟨245, true, (409343/1000000)⟩, ⟨239, true, (469993/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 1, [30, 74, 72], ⟨458, true, (7347/25000)⟩⟩, ⟨.polynomial 73, [76, 75, 21], ⟨478, true, (84991/250000)⟩⟩, ⟨.polynomial 75, [11, 81, 37, 4, 58], ⟨237, true, (255497/1000000)⟩⟩, ⟨.polynomial 76, [38, 81, 90, 21, 54], ⟨138, true, (178077/1000000)⟩⟩, ⟨.polynomial 77, [91, 20, 11, 82, 55], ⟨389, true, (73517/500000)⟩⟩, ⟨.polynomial 78, [85, 83, 45, 1, 36], ⟨358, true, (35613/250000)⟩⟩, ⟨.polynomial 101, [5, 49, 82, 54, 58], ⟨145, true, (9211/62500)⟩⟩, ⟨.polynomial 8, [13, 80, 92, 83, 54], ⟨259, true, (117439/500000)⟩⟩]
def state24 : List Endpoint := [⟨259, true, (117439/500000)⟩, ⟨145, true, (9211/62500)⟩, ⟨358, true, (35613/250000)⟩, ⟨389, true, (73517/500000)⟩, ⟨138, true, (178077/1000000)⟩, ⟨237, true, (255497/1000000)⟩, ⟨478, true, (84991/250000)⟩, ⟨458, true, (7347/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 10, [11, 81, 88, 84, 55], ⟨359, true, (272779/1000000)⟩⟩, ⟨.polynomial 81, [100, 9, 97, 44, 78], ⟨129, true, (27317/250000)⟩⟩, ⟨.polynomial 13, [93, 83, 10, 3, 44], ⟨149, true, (82681/500000)⟩⟩, ⟨.polynomial 15, [97, 51, 16, 93, 62], ⟨456, true, (5647/50000)⟩⟩, ⟨.polynomial 82, [84, 21, 90, 18, 6, 98, 72], ⟨356, true, (75169/500000)⟩⟩, ⟨.polynomial 20, [28, 97, 15, 105, 102, 21, 74], ⟨37, true, (261077/1000000)⟩⟩, ⟨.polynomial 84, [103, 18, 12, 106, 53, 98, 75], ⟨78, true, (250131/1000000)⟩⟩, ⟨.polynomial 85, [25, 99, 86, 107, 47, 100, 38], ⟨17, true, (83519/500000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (83519/500000)⟩, ⟨78, true, (250131/1000000)⟩, ⟨37, true, (261077/1000000)⟩, ⟨356, true, (75169/500000)⟩, ⟨456, true, (5647/50000)⟩, ⟨149, true, (82681/500000)⟩, ⟨129, true, (27317/250000)⟩, ⟨359, true, (272779/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 86, [18, 8, 93, 22, 17, 100, 79], ⟨479, true, (114543/500000)⟩⟩, ⟨.polynomial 87, [66, 101, 88, 23, 92, 102, 40], ⟨147, true, (160069/1000000)⟩⟩, ⟨.polynomial 102, [30, 99, 90, 33, 29, 100, 75], ⟨68, true, (77453/250000)⟩⟩, ⟨.polynomial 89, [24, 100, 91, 28, 23, 101, 76], ⟨268, true, (37667/125000)⟩⟩, ⟨.polynomial 103, [46, 101, 56, 102, 92, 22, 77], ⟨678, true, (159901/1000000)⟩⟩, ⟨.polynomial 104, [105, 21, 40, 56, 13, 100, 55], ⟨279, true, (41537/250000)⟩⟩, ⟨.polynomial 105, [114, 99, 106, 35, 43, 13, 84], ⟨57, true, (122121/1000000)⟩⟩, ⟨.polynomial 28, [117, 11, 37, 109, 115, 105, 86], ⟨46, true, (26617/250000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (26617/250000)⟩, ⟨57, true, (122121/1000000)⟩, ⟨279, true, (41537/250000)⟩, ⟨678, true, (159901/1000000)⟩, ⟨268, true, (37667/125000)⟩, ⟨68, true, (77453/250000)⟩, ⟨147, true, (160069/1000000)⟩, ⟨479, true, (114543/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨46, true, (26617/250000)⟩, ⟨57, true, (122121/1000000)⟩, ⟨279, true, (41537/250000)⟩, ⟨678, true, (159901/1000000)⟩, ⟨268, true, (37667/125000)⟩, ⟨68, true, (77453/250000)⟩, ⟨147, true, (160069/1000000)⟩, ⟨479, true, (114543/500000)⟩, ⟨17, true, (83519/500000)⟩, ⟨78, true, (250131/1000000)⟩, ⟨37, true, (261077/1000000)⟩, ⟨356, true, (75169/500000)⟩, ⟨456, true, (5647/50000)⟩, ⟨149, true, (82681/500000)⟩, ⟨129, true, (27317/250000)⟩, ⟨359, true, (272779/1000000)⟩, ⟨259, true, (117439/500000)⟩, ⟨145, true, (9211/62500)⟩, ⟨358, true, (35613/250000)⟩, ⟨389, true, (73517/500000)⟩, ⟨138, true, (178077/1000000)⟩, ⟨237, true, (255497/1000000)⟩, ⟨139, true, (30659/100000)⟩, ⟨347, true, (382597/1000000)⟩, ⟨258, true, (564131/1000000)⟩, ⟨256, true, (402567/1000000)⟩, ⟨235, true, (269447/500000)⟩, ⟨234, true, (236001/500000)⟩, ⟨58, true, (35201/62500)⟩, ⟨34, true, (515333/1000000)⟩, ⟨369, true, (237423/1000000)⟩, ⟨367, true, (196597/1000000)⟩, ⟨27, true, (4197/40000)⟩, ⟨26, true, (68901/500000)⟩, ⟨347, false, (246101/500000)⟩, ⟨457, true, (87491/500000)⟩, ⟨135, false, (165887/250000)⟩, ⟨123, true, (57297/125000)⟩, ⟨357, true, (203847/1000000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨478, false, (89523378737/200000000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨258, false, (102738677113/125000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 28, 29, 32, 33, 35, 39, 40, 41, 45, 48, 49, 51, 58, 59, 61, 68, 69, 70, 71, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 106, [71, 77, 76, 73, 37, 12, 54], ⟨146, true, (183727/1000000)⟩⟩, ⟨.polynomial 91, [65, 74, 23, 13, 16, 0, 37], ⟨469, true, (70373/500000)⟩⟩, ⟨.polynomial 92, [87, 37, 28, 82, 85, 25, 63], ⟨247, true, (38717/250000)⟩⟩, ⟨.polynomial 107, [32, 66, 76, 31, 3, 21, 49], ⟨36, true, (159409/500000)⟩⟩, ⟨.polynomial 94, [31, 67, 77, 28, 81, 22, 50], ⟨236, true, (302629/1000000)⟩⟩, ⟨.polynomial 33, [22, 74, 76, 70, 79, 68, 53], ⟨168, true, (292647/1000000)⟩⟩, ⟨.polynomial 36, [2, 6, 79], ⟨34, true, (259143/500000)⟩⟩, ⟨.polynomial 108, [17, 8, 45], ⟨35, true, (117409/200000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (117409/200000)⟩, ⟨34, true, (259143/500000)⟩, ⟨168, true, (292647/1000000)⟩, ⟨236, true, (302629/1000000)⟩, ⟨36, true, (159409/500000)⟩, ⟨247, true, (38717/250000)⟩, ⟨469, true, (70373/500000)⟩, ⟨146, true, (183727/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [8, 13, 73], ⟨48, true, (3183/6250)⟩⟩, ⟨.polynomial 40, [4, 86, 82], ⟨234, true, (488629/1000000)⟩⟩, ⟨.polynomial 95, [31, 85, 48], ⟨235, true, (69043/125000)⟩⟩, ⟨.polynomial 96, [8, 86, 46], ⟨245, true, (8457/20000)⟩⟩, ⟨.polynomial 41, [89, 16, 77], ⟨248, true, (60917/125000)⟩⟩, ⟨.polynomial 42, [10, 15, 20], ⟨249, true, (275051/500000)⟩⟩, ⟨.polynomial 44, [87, 25, 26], ⟨345, true, (178139/500000)⟩⟩, ⟨.polynomial 46, [88, 45, 13], ⟨349, true, (471169/1000000)⟩⟩]
def state28 : List Endpoint := [⟨349, true, (471169/1000000)⟩, ⟨345, true, (178139/500000)⟩, ⟨249, true, (275051/500000)⟩, ⟨248, true, (60917/125000)⟩, ⟨245, true, (8457/20000)⟩, ⟨235, true, (69043/125000)⟩, ⟨234, true, (488629/1000000)⟩, ⟨48, true, (3183/6250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [82, 81, 19], ⟨478, true, (345901/1000000)⟩⟩, ⟨.polynomial 52, [4, 62], ⟨278, true, (2741/10000)⟩⟩, ⟨.polynomial 54, [3, 52], ⟨457, true, (184859/1000000)⟩⟩, ⟨.polynomial 55, [42, 67], ⟨357, true, (27067/125000)⟩⟩, ⟨.polynomial 56, [3, 66], ⟨578, true, (223437/1000000)⟩⟩, ⟨.polynomial 57, [11], ⟨123, true, (488629/1000000)⟩⟩, ⟨.polynomial 58, [39], ⟨134, false, (53289/62500)⟩⟩, ⟨.polynomial 59, [8], ⟨135, false, (321861/500000)⟩⟩]
def state29 : List Endpoint := [⟨135, false, (321861/500000)⟩, ⟨134, false, (53289/62500)⟩, ⟨123, true, (488629/1000000)⟩, ⟨578, true, (223437/1000000)⟩, ⟨357, true, (27067/125000)⟩, ⟨457, true, (184859/1000000)⟩, ⟨278, true, (2741/10000)⟩, ⟨478, true, (345901/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [83, 5, 25, 104, 57, 101, 49], ⟨267, true, (3781/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [80, 98, 102, 20, 57, 35, 105], ⟨67, true, (119427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [81, 99, 103, 21, 4, 3], ⟨136, false, (265263/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [82, 100, 104, 22, 15, 12], ⟨456, true, (114389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [83, 101, 105, 23, 14, 12], ⟨469, true, (149939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [84, 102, 106, 24, 45, 44, 96], ⟨569, true, (2191/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [84, 10, 105, 51, 113, 22], ⟨57, true, (12469/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [85, 11, 106, 52, 9, 107], ⟨127, true, (185127/1000000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (185127/1000000)⟩, ⟨57, true, (12469/100000)⟩, ⟨569, true, (2191/15625)⟩, ⟨469, true, (149939/1000000)⟩, ⟨456, true, (114389/1000000)⟩, ⟨136, false, (265263/500000)⟩, ⟨67, true, (119427/1000000)⟩, ⟨267, true, (3781/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [86, 12, 107, 53, 108, 103], ⟨157, true, (87269/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [87, 13, 108, 54, 47, 55, 97], ⟨179, true, (62151/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [87, 102, 36, 55, 22, 19, 101], ⟨457, true, (6019/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [88, 103, 37, 56, 60, 46, 5], ⟨567, true, (175129/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [85, 15, 18, 111, 91, 84, 108], ⟨347, false, (244037/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,8, false⟩, [77, 99, 12, 5, 115, 57, 106], ⟨378, true, (55573/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [86, 10, 49, 111, 123, 122, 121], ⟨26, true, (139627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [87, 11, 50, 112, 93, 91], ⟨256, false, (110637/200000)⟩⟩]
def state31 : List Endpoint := [⟨256, false, (110637/200000)⟩, ⟨26, true, (139627/1000000)⟩, ⟨378, true, (55573/500000)⟩, ⟨347, false, (244037/500000)⟩, ⟨567, true, (175129/1000000)⟩, ⟨457, true, (6019/31250)⟩, ⟨179, true, (62151/500000)⟩, ⟨157, true, (87269/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨256, false, (110637/200000)⟩, ⟨26, true, (139627/1000000)⟩, ⟨378, true, (55573/500000)⟩, ⟨347, false, (244037/500000)⟩, ⟨567, true, (175129/1000000)⟩, ⟨457, true, (6019/31250)⟩, ⟨179, true, (62151/500000)⟩, ⟨157, true, (87269/500000)⟩, ⟨57, true, (12469/100000)⟩, ⟨569, true, (2191/15625)⟩, ⟨469, true, (149939/1000000)⟩, ⟨456, true, (114389/1000000)⟩, ⟨136, false, (265263/500000)⟩, ⟨67, true, (119427/1000000)⟩, ⟨267, true, (3781/25000)⟩, ⟨135, false, (321861/500000)⟩, ⟨134, false, (53289/62500)⟩, ⟨123, true, (488629/1000000)⟩, ⟨578, true, (223437/1000000)⟩, ⟨357, true, (27067/125000)⟩, ⟨278, true, (2741/10000)⟩, ⟨349, true, (471169/1000000)⟩, ⟨249, true, (275051/500000)⟩, ⟨248, true, (60917/125000)⟩, ⟨235, true, (69043/125000)⟩, ⟨234, true, (488629/1000000)⟩, ⟨48, true, (3183/6250)⟩, ⟨35, true, (117409/200000)⟩, ⟨34, true, (259143/500000)⟩, ⟨168, true, (292647/1000000)⟩, ⟨247, true, (38717/250000)⟩, ⟨146, true, (183727/1000000)⟩, ⟨46, true, (26617/250000)⟩, ⟨279, true, (41537/250000)⟩, ⟨147, true, (160069/1000000)⟩, ⟨17, true, (83519/500000)⟩, ⟨78, true, (250131/1000000)⟩, ⟨37, true, (261077/1000000)⟩, ⟨356, true, (75169/500000)⟩, ⟨149, true, (82681/500000)⟩, ⟨359, true, (272779/1000000)⟩, ⟨389, true, (73517/500000)⟩, ⟨138, true, (178077/1000000)⟩, ⟨347, true, (382597/1000000)⟩, ⟨367, true, (196597/1000000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 29, 30, 31, 32, 33, 34, 37, 39, 40, 42, 46, 48, 49, 50, 51, 53, 55, 59, 60, 63, 71, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [16, 34, 74, 43, 25, 17], ⟨237, true, (272559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, false⟩, [4, 71, 45, 78, 53, 73], ⟨369, false, (483019/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 9, 76, 21, 91, 89, 88], ⟨27, true, (105293/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 6,8, true⟩, [18, 10, 77, 22, 76, 70, 32], ⟨678, true, (160157/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 70, 48, 78, 44, 72, 13], ⟨579, true, (132793/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [56, 72, 74, 16, 33, 32, 90], ⟨36, true, (16453/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [57, 73, 75, 17, 31, 30, 88], ⟨236, true, (156267/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [58, 74, 76, 18, 85, 82, 49], ⟨136, true, (407551/1000000)⟩⟩]
def state32 : List Endpoint := [⟨136, true, (407551/1000000)⟩, ⟨236, true, (156267/500000)⟩, ⟨36, true, (16453/50000)⟩, ⟨579, true, (132793/1000000)⟩, ⟨678, true, (160157/1000000)⟩, ⟨27, true, (105293/1000000)⟩, ⟨369, false, (483019/1000000)⟩, ⟨237, true, (272559/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [59, 75, 77, 19, 51, 27, 10], ⟨367, true, (51977/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [60, 76, 78, 20, 30, 49, 50], ⟨369, true, (262551/1000000)⟩⟩, ⟨.polynomial 61, [4, 42, 87], ⟨34, true, (33033/62500)⟩⟩, ⟨.polynomial 97, [48, 19, 30], ⟨35, true, (602303/1000000)⟩⟩, ⟨.polynomial 98, [20, 25, 16], ⟨56, true, (209623/500000)⟩⟩, ⟨.polynomial 99, [21, 49, 31], ⟨58, true, (299129/500000)⟩⟩, ⟨.polynomial 64, [49, 27, 80], ⟨16, true, (75893/200000)⟩⟩, ⟨.polynomial 0, [8, 96, 92], ⟨234, true, (249267/500000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (249267/500000)⟩, ⟨16, true, (75893/200000)⟩, ⟨58, true, (299129/500000)⟩, ⟨56, true, (209623/500000)⟩, ⟨35, true, (602303/1000000)⟩, ⟨34, true, (33033/62500)⟩, ⟨369, true, (262551/1000000)⟩, ⟨367, true, (51977/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 65, [15, 95, 35], ⟨235, true, (116419/200000)⟩⟩, ⟨.polynomial 66, [16, 50, 89], ⟨239, true, (531707/1000000)⟩⟩, ⟨.polynomial 67, [48, 97, 23], ⟨245, true, (110119/250000)⟩⟩, ⟨.polynomial 68, [98, 33, 23], ⟨256, true, (419369/1000000)⟩⟩, ⟨.polynomial 69, [99, 40, 38], ⟨258, true, (590537/1000000)⟩⟩, ⟨.polynomial 100, [98, 59, 32], ⟨345, true, (357727/1000000)⟩⟩, ⟨.polynomial 70, [99, 13, 92], ⟨347, true, (98477/250000)⟩⟩, ⟨.polynomial 71, [100, 13, 33], ⟨349, true, (50549/100000)⟩⟩]
def state34 : List Endpoint := [⟨349, true, (50549/100000)⟩, ⟨347, true, (98477/250000)⟩, ⟨345, true, (357727/1000000)⟩, ⟨258, true, (590537/1000000)⟩, ⟨256, true, (419369/1000000)⟩, ⟨245, true, (110119/250000)⟩, ⟨239, true, (531707/1000000)⟩, ⟨235, true, (116419/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 72, [98, 96, 30], ⟨139, true, (155151/500000)⟩⟩, ⟨.polynomial 1, [36, 94, 92], ⟨458, true, (300389/1000000)⟩⟩, ⟨.polynomial 73, [96, 95, 22], ⟨478, true, (346157/1000000)⟩⟩, ⟨.polynomial 75, [11, 101, 44, 4, 43], ⟨237, true, (280121/1000000)⟩⟩, ⟨.polynomial 109, [11, 101, 110, 66, 78], ⟨358, true, (76117/500000)⟩⟩, ⟨.polynomial 76, [46, 102, 111, 21, 79], ⟨138, true, (46567/250000)⟩⟩, ⟨.polynomial 77, [112, 20, 12, 103, 80], ⟨389, true, (41271/250000)⟩⟩, ⟨.polynomial 110, [112, 7, 53, 108, 90], ⟨469, true, (77489/500000)⟩⟩]
def state35 : List Endpoint := [⟨469, true, (77489/500000)⟩, ⟨389, true, (41271/250000)⟩, ⟨138, true, (46567/250000)⟩, ⟨358, true, (76117/500000)⟩, ⟨237, true, (280121/1000000)⟩, ⟨478, true, (346157/1000000)⟩, ⟨458, true, (300389/1000000)⟩, ⟨139, true, (155151/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨469, true, (77489/500000)⟩, ⟨389, true, (41271/250000)⟩, ⟨138, true, (46567/250000)⟩, ⟨358, true, (76117/500000)⟩, ⟨237, true, (280121/1000000)⟩, ⟨478, true, (346157/1000000)⟩, ⟨458, true, (300389/1000000)⟩, ⟨139, true, (155151/500000)⟩, ⟨349, true, (50549/100000)⟩, ⟨347, true, (98477/250000)⟩, ⟨345, true, (357727/1000000)⟩, ⟨258, true, (590537/1000000)⟩, ⟨256, true, (419369/1000000)⟩, ⟨245, true, (110119/250000)⟩, ⟨235, true, (116419/200000)⟩, ⟨234, true, (249267/500000)⟩, ⟨16, true, (75893/200000)⟩, ⟨58, true, (299129/500000)⟩, ⟨56, true, (209623/500000)⟩, ⟨35, true, (602303/1000000)⟩, ⟨34, true, (33033/62500)⟩, ⟨369, true, (262551/1000000)⟩, ⟨367, true, (51977/250000)⟩, ⟨136, true, (407551/1000000)⟩, ⟨579, true, (132793/1000000)⟩, ⟨27, true, (105293/1000000)⟩, ⟨369, false, (483019/1000000)⟩, ⟨256, false, (110637/200000)⟩, ⟨26, true, (139627/1000000)⟩, ⟨347, false, (244037/500000)⟩, ⟨567, true, (175129/1000000)⟩, ⟨457, true, (6019/31250)⟩, ⟨67, true, (119427/1000000)⟩, ⟨135, false, (321861/500000)⟩, ⟨134, false, (53289/62500)⟩, ⟨123, true, (488629/1000000)⟩, ⟨578, true, (223437/1000000)⟩, ⟨357, true, (27067/125000)⟩, ⟨248, true, (60917/125000)⟩, ⟨48, true, (3183/6250)⟩, ⟨247, true, (38717/250000)⟩, ⟨146, true, (183727/1000000)⟩, ⟨356, true, (75169/500000)⟩, ⟨149, true, (82681/500000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨245, false, (159128969577/250000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 32, 33, 35, 36, 37, 45, 47, 48, 49, 50, 51, 55, 58, 62, 63, 70, 71, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 111, [10, 43, 77, 70, 51], ⟨145, true, (152887/1000000)⟩⟩, ⟨.polynomial 112, [87, 31, 19, 79, 28], ⟨57, true, (63431/500000)⟩⟩, ⟨.polynomial 8, [15, 69, 81, 72, 49], ⟨259, true, (12217/50000)⟩⟩, ⟨.polynomial 9, [77, 9, 6, 2, 55], ⟨158, true, (85691/200000)⟩⟩, ⟨.polynomial 10, [14, 71, 78, 74, 51], ⟨359, true, (69413/250000)⟩⟩, ⟨.polynomial 12, [11, 72, 75, 1, 52], ⟨589, true, (221511/1000000)⟩⟩, ⟨.polynomial 81, [91, 13, 88, 41, 69], ⟨129, true, (114119/1000000)⟩⟩, ⟨.polynomial 13, [84, 74, 14, 6, 40], ⟨149, true, (173961/1000000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (173961/1000000)⟩, ⟨129, true, (114119/1000000)⟩, ⟨589, true, (221511/1000000)⟩, ⟨359, true, (69413/250000)⟩, ⟨158, true, (85691/200000)⟩, ⟨259, true, (12217/50000)⟩, ⟨57, true, (63431/500000)⟩, ⟨145, true, (152887/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 15, [88, 50, 20, 84, 57], ⟨456, true, (29603/250000)⟩⟩, ⟨.polynomial 82, [75, 24, 81, 22, 12, 89, 63], ⟨356, true, (160243/1000000)⟩⟩, ⟨.polynomial 20, [30, 88, 19, 96, 93, 24, 65], ⟨37, true, (136241/500000)⟩⟩, ⟨.polynomial 84, [94, 22, 16, 97, 50, 89, 66], ⟨78, true, (257543/1000000)⟩⟩, ⟨.polynomial 85, [28, 90, 77, 98, 44, 91, 39], ⟨17, true, (172207/1000000)⟩⟩, ⟨.polynomial 86, [22, 10, 84, 26, 21, 91, 70], ⟨479, true, (123289/500000)⟩⟩, ⟨.polynomial 87, [55, 92, 79, 27, 83, 93, 41], ⟨147, true, (166047/1000000)⟩⟩, ⟨.polynomial 102, [33, 90, 81, 35, 32, 91, 67], ⟨68, true, (323817/1000000)⟩⟩]
def state37 : List Endpoint := [⟨68, true, (323817/1000000)⟩, ⟨147, true, (166047/1000000)⟩, ⟨479, true, (123289/500000)⟩, ⟨17, true, (172207/1000000)⟩, ⟨78, true, (257543/1000000)⟩, ⟨37, true, (136241/500000)⟩, ⟨356, true, (160243/1000000)⟩, ⟨456, true, (29603/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 113, [56, 18, 21, 51, 54, 89, 50], ⟨278, true, (285367/1000000)⟩⟩, ⟨.polynomial 104, [95, 24, 41, 52, 14, 90, 50], ⟨279, true, (180929/1000000)⟩⟩, ⟨.polynomial 90, [85, 94, 10, 8, 88, 41, 44], ⟨145, true, (154087/1000000)⟩⟩, ⟨.polynomial 28, [107, 10, 38, 99, 105, 95, 76], ⟨46, true, (55941/500000)⟩⟩, ⟨.polynomial 106, [94, 100, 99, 96, 55, 11, 77], ⟨146, true, (4797/25000)⟩⟩, ⟨.polynomial 92, [109, 52, 35, 104, 107, 30, 85], ⟨247, true, (163699/1000000)⟩⟩, ⟨.polynomial 107, [42, 88, 98, 39, 2, 25, 72], ⟨36, true, (67271/200000)⟩⟩, ⟨.polynomial 94, [38, 89, 99, 34, 103, 26, 73], ⟨236, true, (159367/500000)⟩⟩]
def state38 : List Endpoint := [⟨236, true, (159367/500000)⟩, ⟨36, true, (67271/200000)⟩, ⟨247, true, (163699/1000000)⟩, ⟨146, true, (4797/25000)⟩, ⟨46, true, (55941/500000)⟩, ⟨145, true, (154087/1000000)⟩, ⟨279, true, (180929/1000000)⟩, ⟨278, true, (285367/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 114, [39, 90, 37, 96, 38, 92, 76], ⟨268, true, (79649/250000)⟩⟩, ⟨.polynomial 34, [56, 97, 62, 93, 34, 91, 77], ⟨678, true, (168199/1000000)⟩⟩, ⟨.polynomial 36, [3, 6, 102], ⟨34, true, (541237/1000000)⟩⟩, ⟨.polynomial 108, [16, 25, 64], ⟨35, true, (15397/25000)⟩⟩, ⟨.polynomial 39, [8, 12, 96], ⟨48, true, (528699/1000000)⟩⟩, ⟨.polynomial 40, [5, 109, 105], ⟨234, true, (252367/500000)⟩⟩, ⟨.polynomial 95, [34, 108, 67], ⟨235, true, (589657/1000000)⟩⟩, ⟨.polynomial 115, [111, 58, 79], ⟨245, false, (159093/250000)⟩⟩]
def state39 : List Endpoint := [⟨245, false, (159093/250000)⟩, ⟨235, true, (589657/1000000)⟩, ⟨234, true, (252367/500000)⟩, ⟨48, true, (528699/1000000)⟩, ⟨35, true, (15397/25000)⟩, ⟨34, true, (541237/1000000)⟩, ⟨678, true, (168199/1000000)⟩, ⟨268, true, (79649/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨245, false, (159093/250000)⟩, ⟨235, true, (589657/1000000)⟩, ⟨234, true, (252367/500000)⟩, ⟨48, true, (528699/1000000)⟩, ⟨35, true, (15397/25000)⟩, ⟨34, true, (541237/1000000)⟩, ⟨678, true, (168199/1000000)⟩, ⟨268, true, (79649/250000)⟩, ⟨236, true, (159367/500000)⟩, ⟨247, true, (163699/1000000)⟩, ⟨146, true, (4797/25000)⟩, ⟨46, true, (55941/500000)⟩, ⟨145, true, (154087/1000000)⟩, ⟨279, true, (180929/1000000)⟩, ⟨278, true, (285367/1000000)⟩, ⟨147, true, (166047/1000000)⟩, ⟨479, true, (123289/500000)⟩, ⟨17, true, (172207/1000000)⟩, ⟨78, true, (257543/1000000)⟩, ⟨37, true, (136241/500000)⟩, ⟨356, true, (160243/1000000)⟩, ⟨456, true, (29603/250000)⟩, ⟨149, true, (173961/1000000)⟩, ⟨129, true, (114119/1000000)⟩, ⟨589, true, (221511/1000000)⟩, ⟨359, true, (69413/250000)⟩, ⟨259, true, (12217/50000)⟩, ⟨57, true, (63431/500000)⟩, ⟨469, true, (77489/500000)⟩, ⟨389, true, (41271/250000)⟩, ⟨138, true, (46567/250000)⟩, ⟨358, true, (76117/500000)⟩, ⟨237, true, (280121/1000000)⟩, ⟨139, true, (155151/500000)⟩, ⟨347, true, (98477/250000)⟩, ⟨256, true, (419369/1000000)⟩, ⟨369, true, (262551/1000000)⟩, ⟨367, true, (51977/250000)⟩, ⟨27, true, (105293/1000000)⟩, ⟨26, true, (139627/1000000)⟩, ⟨347, false, (244037/500000)⟩, ⟨457, true, (6019/31250)⟩, ⟨578, true, (223437/1000000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨24, true, (178075010091/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 39, 41, 44, 53, 54, 57, 60, 61, 63, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 96, [9, 76, 41], ⟨245, true, (449307/1000000)⟩⟩, ⟨.polynomial 41, [79, 8, 67], ⟨248, true, (126149/250000)⟩⟩, ⟨.polynomial 42, [11, 15, 18], ⟨249, true, (295603/500000)⟩⟩, ⟨.polynomial 116, [79, 17, 45], ⟨258, true, (150451/250000)⟩⟩, ⟨.polynomial 44, [78, 24, 25], ⟨345, true, (74331/200000)⟩⟩, ⟨.polynomial 46, [79, 41, 33], ⟨349, true, (510529/1000000)⟩⟩, ⟨.polynomial 49, [73, 72, 12], ⟨478, true, (354199/1000000)⟩⟩, ⟨.polynomial 54, [2, 47], ⟨457, true, (97169/500000)⟩⟩]
def state40 : List Endpoint := [⟨457, true, (97169/500000)⟩, ⟨478, true, (354199/1000000)⟩, ⟨349, true, (510529/1000000)⟩, ⟨345, true, (74331/200000)⟩, ⟨258, true, (150451/250000)⟩, ⟨249, true, (295603/500000)⟩, ⟨248, true, (126149/250000)⟩, ⟨245, true, (449307/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 55, [42, 59], ⟨357, true, (222937/1000000)⟩⟩, ⟨.polynomial 57, [11], ⟨123, true, (252367/500000)⟩⟩, ⟨.polynomial 58, [22], ⟨134, false, (845913/1000000)⟩⟩, ⟨.polynomial 59, [6], ⟨135, false, (125669/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [72, 4, 39, 93, 51, 90, 47], ⟨267, true, (154919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [69, 87, 91, 21, 51, 32, 94], ⟨67, true, (24231/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [70, 88, 92, 22, 4, 3], ⟨136, false, (523421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [71, 89, 93, 23, 14, 10], ⟨456, true, (120531/1000000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (120531/1000000)⟩, ⟨136, false, (523421/1000000)⟩, ⟨67, true, (24231/200000)⟩, ⟨267, true, (154919/1000000)⟩, ⟨135, false, (125669/200000)⟩, ⟨134, false, (845913/1000000)⟩, ⟨123, true, (252367/500000)⟩, ⟨357, true, (222937/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [72, 90, 94, 24, 13, 10], ⟨469, true, (161753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [73, 91, 95, 25, 43, 42, 85], ⟨569, true, (142329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [73, 9, 94, 50, 102, 22], ⟨57, true, (25961/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [74, 10, 95, 51, 9, 96], ⟨127, true, (24889/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [75, 11, 96, 52, 76, 71], ⟨347, false, (483571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [76, 12, 97, 53, 98, 93], ⟨157, true, (44413/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [77, 13, 98, 54, 45, 55, 87], ⟨179, true, (126351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [77, 92, 36, 55, 22, 18, 91], ⟨457, true, (102417/500000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (102417/500000)⟩, ⟨179, true, (126351/1000000)⟩, ⟨157, true, (44413/250000)⟩, ⟨347, false, (483571/1000000)⟩, ⟨127, true, (24889/125000)⟩, ⟨57, true, (25961/200000)⟩, ⟨569, true, (142329/1000000)⟩, ⟨469, true, (161753/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [78, 93, 37, 56, 59, 44, 6], ⟨567, true, (5661/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [79, 94, 38, 57, 21, 56, 49], ⟨578, true, (23417/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,8, false⟩, [70, 89, 13, 6, 105, 56, 96], ⟨378, true, (113377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [78, 11, 47, 101, 113, 112, 111], ⟨26, true, (5661/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [79, 12, 48, 102, 83, 28], ⟨256, false, (110133/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [18, 44, 100, 63, 31, 19], ⟨237, true, (11621/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, false⟩, [9, 97, 67, 104, 80, 99], ⟨369, false, (479983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 9, 102, 22, 117, 115, 114], ⟨27, true, (52797/500000)⟩⟩]
def state43 : List Endpoint := [⟨27, true, (52797/500000)⟩, ⟨369, false, (479983/1000000)⟩, ⟨237, true, (11621/40000)⟩, ⟨256, false, (110133/200000)⟩, ⟨26, true, (5661/40000)⟩, ⟨378, true, (113377/1000000)⟩, ⟨578, true, (23417/100000)⟩, ⟨567, true, (5661/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 95, 69, 103, 57, 97, 14], ⟨579, true, (134573/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [82, 97, 99, 17, 38, 37, 115], ⟨36, true, (342357/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [83, 98, 100, 18, 36, 35, 113], ⟨236, true, (326251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [84, 99, 101, 19, 110, 107, 65], ⟨136, true, (25721/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [85, 100, 102, 20, 70, 27, 9], ⟨367, true, (106771/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [86, 101, 103, 21, 31, 62, 66], ⟨369, true, (282689/1000000)⟩⟩, ⟨.polynomial 61, [4, 49, 112], ⟨34, true, (547239/1000000)⟩⟩, ⟨.polynomial 97, [58, 20, 30], ⟨35, true, (78153/125000)⟩⟩]
def state44 : List Endpoint := [⟨35, true, (78153/125000)⟩, ⟨34, true, (547239/1000000)⟩, ⟨369, true, (282689/1000000)⟩, ⟨367, true, (106771/500000)⟩, ⟨136, true, (25721/62500)⟩, ⟨236, true, (326251/1000000)⟩, ⟨36, true, (342357/1000000)⟩, ⟨579, true, (134573/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨35, true, (78153/125000)⟩, ⟨34, true, (547239/1000000)⟩, ⟨369, true, (282689/1000000)⟩, ⟨367, true, (106771/500000)⟩, ⟨136, true, (25721/62500)⟩, ⟨236, true, (326251/1000000)⟩, ⟨579, true, (134573/1000000)⟩, ⟨27, true, (52797/500000)⟩, ⟨369, false, (479983/1000000)⟩, ⟨237, true, (11621/40000)⟩, ⟨256, false, (110133/200000)⟩, ⟨26, true, (5661/40000)⟩, ⟨578, true, (23417/100000)⟩, ⟨567, true, (5661/31250)⟩, ⟨457, true, (102417/500000)⟩, ⟨179, true, (126351/1000000)⟩, ⟨57, true, (25961/200000)⟩, ⟨469, true, (161753/1000000)⟩, ⟨456, true, (120531/1000000)⟩, ⟨67, true, (24231/200000)⟩, ⟨267, true, (154919/1000000)⟩, ⟨135, false, (125669/200000)⟩, ⟨134, false, (845913/1000000)⟩, ⟨123, true, (252367/500000)⟩, ⟨357, true, (222937/1000000)⟩, ⟨478, true, (354199/1000000)⟩, ⟨249, true, (295603/500000)⟩, ⟨248, true, (126149/250000)⟩, ⟨245, false, (159093/250000)⟩, ⟨48, true, (528699/1000000)⟩, ⟨247, true, (163699/1000000)⟩, ⟨146, true, (4797/25000)⟩, ⟨279, true, (180929/1000000)⟩, ⟨278, true, (285367/1000000)⟩, ⟨17, true, (172207/1000000)⟩, ⟨78, true, (257543/1000000)⟩, ⟨356, true, (160243/1000000)⟩, ⟨149, true, (173961/1000000)⟩, ⟨358, true, (76117/500000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨349, false, (809066029981/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 21, 23, 24, 26, 27, 28, 29, 30, 31, 33, 37, 38, 40, 43, 49, 50, 53, 54, 57, 58, 60, 62, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124, 126] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 98, [16, 19, 13], ⟨56, true, (27007/62500)⟩⟩, ⟨.polynomial 99, [17, 36, 13], ⟨58, true, (310759/500000)⟩⟩, ⟨.polynomial 64, [36, 21, 61], ⟨16, true, (193181/500000)⟩⟩, ⟨.polynomial 0, [8, 76, 73], ⟨234, true, (512251/1000000)⟩⟩, ⟨.polynomial 65, [13, 75, 28], ⟨235, true, (303231/500000)⟩⟩, ⟨.polynomial 66, [14, 37, 70], ⟨239, true, (282227/500000)⟩⟩, ⟨.polynomial 67, [36, 77, 20], ⟨245, true, (461533/1000000)⟩⟩, ⟨.polynomial 68, [78, 27, 20], ⟨256, true, (429071/1000000)⟩⟩]
def state45 : List Endpoint := [⟨256, true, (429071/1000000)⟩, ⟨245, true, (461533/1000000)⟩, ⟨239, true, (282227/500000)⟩, ⟨235, true, (303231/500000)⟩, ⟨234, true, (512251/1000000)⟩, ⟨16, true, (193181/500000)⟩, ⟨58, true, (310759/500000)⟩, ⟨56, true, (27007/62500)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 69, [79, 41, 20], ⟨258, true, (612537/1000000)⟩⟩, ⟨.polynomial 100, [79, 45, 27], ⟨345, true, (186887/500000)⟩⟩, ⟨.polynomial 117, [80, 14, 41], ⟨134, true, (21763/31250)⟩⟩, ⟨.polynomial 70, [81, 14, 74], ⟨347, true, (199771/500000)⟩⟩, ⟨.polynomial 71, [82, 14, 29], ⟨349, true, (268721/500000)⟩⟩, ⟨.polynomial 72, [80, 78, 28], ⟨139, true, (312351/1000000)⟩⟩, ⟨.polynomial 1, [32, 76, 74], ⟨458, true, (306531/1000000)⟩⟩, ⟨.polynomial 118, [94, 8, 93, 11, 66], ⟨24, true, (44889/250000)⟩⟩]
def state46 : List Endpoint := [⟨24, true, (44889/250000)⟩, ⟨458, true, (306531/1000000)⟩, ⟨139, true, (312351/1000000)⟩, ⟨349, true, (268721/500000)⟩, ⟨347, true, (199771/500000)⟩, ⟨134, true, (21763/31250)⟩, ⟨345, true, (186887/500000)⟩, ⟨258, true, (612537/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 119, [95, 54, 16, 90, 67], ⟨38, true, (96777/1000000)⟩⟩, ⟨.polynomial 75, [13, 84, 40, 5, 39], ⟨237, true, (294713/1000000)⟩⟩, ⟨.polynomial 109, [13, 84, 92, 54, 62], ⟨358, true, (159357/1000000)⟩⟩, ⟨.polynomial 76, [42, 85, 93, 23, 63], ⟨138, true, (47611/250000)⟩⟩, ⟨.polynomial 77, [94, 22, 14, 86, 64], ⟨389, true, (44019/250000)⟩⟩, ⟨.polynomial 120, [14, 91, 94, 11, 73], ⟨456, true, (122637/1000000)⟩⟩, ⟨.polynomial 110, [95, 9, 48, 92, 74], ⟨469, true, (20713/125000)⟩⟩, ⟨.polynomial 111, [13, 60, 12, 87, 69], ⟨145, true, (80209/500000)⟩⟩]
def state47 : List Endpoint := [⟨145, true, (80209/500000)⟩, ⟨469, true, (20713/125000)⟩, ⟨456, true, (122637/1000000)⟩, ⟨389, true, (44019/250000)⟩, ⟨138, true, (47611/250000)⟩, ⟨358, true, (159357/1000000)⟩, ⟨237, true, (294713/1000000)⟩, ⟨38, true, (96777/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 112, [102, 37, 23, 95, 34], ⟨57, true, (32891/250000)⟩⟩, ⟨.polynomial 8, [18, 86, 97, 89, 67], ⟨259, true, (12537/50000)⟩⟩, ⟨.polynomial 10, [16, 87, 94, 90, 68], ⟨359, true, (282529/1000000)⟩⟩, ⟨.polynomial 121, [8, 91, 0, 12, 74], ⟨589, true, (228423/1000000)⟩⟩, ⟨.polynomial 81, [105, 14, 103, 51, 85], ⟨129, true, (14589/125000)⟩⟩, ⟨.polynomial 13, [18, 90, 15, 5, 50], ⟨149, true, (182819/1000000)⟩⟩, ⟨.polynomial 82, [90, 26, 96, 23, 11, 103, 79], ⟨356, true, (33279/200000)⟩⟩, ⟨.polynomial 20, [32, 102, 19, 109, 107, 26, 59], ⟨37, true, (56083/200000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (56083/200000)⟩, ⟨356, true, (33279/200000)⟩, ⟨149, true, (182819/1000000)⟩, ⟨129, true, (14589/125000)⟩, ⟨589, true, (228423/1000000)⟩, ⟨359, true, (282529/1000000)⟩, ⟨259, true, (12537/50000)⟩, ⟨57, true, (32891/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 84, [108, 23, 57, 110, 61, 103, 60], ⟨78, true, (16619/62500)⟩⟩, ⟨.polynomial 85, [30, 104, 92, 111, 52, 105, 43], ⟨17, true, (1753/10000)⟩⟩, ⟨.polynomial 86, [22, 8, 99, 27, 21, 105, 85], ⟨479, true, (258441/1000000)⟩⟩, ⟨.polynomial 87, [66, 106, 94, 28, 98, 107, 45], ⟨147, true, (8587/50000)⟩⟩, ⟨.polynomial 102, [35, 105, 96, 37, 34, 106, 83], ⟨68, true, (335303/1000000)⟩⟩, ⟨.polynomial 122, [30, 17, 22, 60, 64, 105, 59], ⟨258, true, (618369/1000000)⟩⟩, ⟨.polynomial 113, [68, 18, 63, 61, 65, 105, 60], ⟨278, true, (30367/100000)⟩⟩, ⟨.polynomial 104, [110, 25, 45, 62, 13, 106, 60], ⟨279, true, (191441/1000000)⟩⟩]
def state49 : List Endpoint := [⟨279, true, (191441/1000000)⟩, ⟨278, true, (30367/100000)⟩, ⟨258, true, (618369/1000000)⟩, ⟨68, true, (335303/1000000)⟩, ⟨147, true, (8587/50000)⟩, ⟨479, true, (258441/1000000)⟩, ⟨17, true, (1753/10000)⟩, ⟨78, true, (16619/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨279, true, (191441/1000000)⟩, ⟨278, true, (30367/100000)⟩, ⟨258, true, (618369/1000000)⟩, ⟨68, true, (335303/1000000)⟩, ⟨147, true, (8587/50000)⟩, ⟨479, true, (258441/1000000)⟩, ⟨17, true, (1753/10000)⟩, ⟨78, true, (16619/62500)⟩, ⟨37, true, (56083/200000)⟩, ⟨356, true, (33279/200000)⟩, ⟨149, true, (182819/1000000)⟩, ⟨129, true, (14589/125000)⟩, ⟨589, true, (228423/1000000)⟩, ⟨359, true, (282529/1000000)⟩, ⟨259, true, (12537/50000)⟩, ⟨57, true, (32891/250000)⟩, ⟨469, true, (20713/125000)⟩, ⟨456, true, (122637/1000000)⟩, ⟨389, true, (44019/250000)⟩, ⟨138, true, (47611/250000)⟩, ⟨358, true, (159357/1000000)⟩, ⟨237, true, (294713/1000000)⟩, ⟨38, true, (96777/1000000)⟩, ⟨24, true, (44889/250000)⟩, ⟨139, true, (312351/1000000)⟩, ⟨347, true, (199771/500000)⟩, ⟨256, true, (429071/1000000)⟩, ⟨245, true, (461533/1000000)⟩, ⟨235, true, (303231/500000)⟩, ⟨234, true, (512251/1000000)⟩, ⟨58, true, (310759/500000)⟩, ⟨35, true, (78153/125000)⟩, ⟨34, true, (547239/1000000)⟩, ⟨369, true, (282689/1000000)⟩, ⟨367, true, (106771/500000)⟩, ⟨136, true, (25721/62500)⟩, ⟨27, true, (52797/500000)⟩, ⟨369, false, (479983/1000000)⟩, ⟨256, false, (110133/200000)⟩, ⟨26, true, (5661/40000)⟩, ⟨578, true, (23417/100000)⟩, ⟨567, true, (5661/31250)⟩, ⟨457, true, (102417/500000)⟩, ⟨67, true, (24231/200000)⟩, ⟨123, true, (252367/500000)⟩, ⟨357, true, (222937/1000000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 32, 33, 35, 36, 38, 40, 41, 42, 43, 44, 47, 48, 50, 51, 52, 53, 54, 59, 63, 64, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 90, [66, 75, 10, 9, 69, 35, 37], ⟨145, true, (80567/500000)⟩⟩, ⟨.polynomial 28, [85, 18, 32, 79, 84, 76, 57], ⟨46, true, (115261/1000000)⟩⟩, ⟨.polynomial 106, [75, 80, 79, 77, 46, 19, 58], ⟨146, true, (98643/500000)⟩⟩, ⟨.polynomial 92, [87, 45, 31, 84, 86, 28, 66], ⟨247, true, (42193/250000)⟩⟩, ⟨.polynomial 107, [36, 69, 79, 34, 2, 24, 55], ⟨36, true, (350819/1000000)⟩⟩, ⟨.polynomial 94, [34, 70, 80, 7, 83, 25, 56], ⟨236, true, (10351/31250)⟩⟩, ⟨.polynomial 114, [35, 71, 33, 77, 34, 73, 58], ⟨268, true, (330983/1000000)⟩⟩, ⟨.polynomial 34, [49, 78, 52, 74, 32, 72, 59], ⟨678, true, (173281/1000000)⟩⟩]
def state50 : List Endpoint := [⟨678, true, (173281/1000000)⟩, ⟨268, true, (330983/1000000)⟩, ⟨236, true, (10351/31250)⟩, ⟨36, true, (350819/1000000)⟩, ⟨247, true, (42193/250000)⟩, ⟨146, true, (98643/500000)⟩, ⟨46, true, (115261/1000000)⟩, ⟨145, true, (80567/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 36, [3, 6, 83], ⟨34, true, (13977/25000)⟩⟩, ⟨.polynomial 108, [17, 24, 54], ⟨35, true, (158729/250000)⟩⟩, ⟨.polynomial 39, [8, 13, 77], ⟨48, true, (135891/250000)⟩⟩, ⟨.polynomial 123, [26, 54, 52], ⟨56, true, (433871/1000000)⟩⟩, ⟨.polynomial 40, [6, 90, 87], ⟨234, true, (32327/62500)⟩⟩, ⟨.polynomial 95, [34, 89, 58], ⟨235, true, (12213/20000)⟩⟩, ⟨.polynomial 115, [92, 52, 63], ⟨245, false, (158463/250000)⟩⟩, ⟨.polynomial 96, [11, 91, 57], ⟨245, true, (233303/500000)⟩⟩]
def state51 : List Endpoint := [⟨245, true, (233303/500000)⟩, ⟨245, false, (158463/250000)⟩, ⟨235, true, (12213/20000)⟩, ⟨234, true, (32327/62500)⟩, ⟨56, true, (433871/1000000)⟩, ⟨48, true, (135891/250000)⟩, ⟨35, true, (158729/250000)⟩, ⟨34, true, (13977/25000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 41, [94, 9, 83], ⟨248, true, (516983/1000000)⟩⟩, ⟨.polynomial 42, [13, 17, 22], ⟨249, true, (309327/500000)⟩⟩, ⟨.polynomial 116, [94, 19, 58], ⟨258, true, (15771/25000)⟩⟩, ⟨.polynomial 44, [94, 28, 36], ⟨345, true, (23877/62500)⟩⟩, ⟨.polynomial 124, [95, 55, 17], ⟨134, true, (350911/500000)⟩⟩, ⟨.polynomial 46, [96, 54, 37], ⟨349, true, (541393/1000000)⟩⟩, ⟨.polynomial 49, [90, 89, 14], ⟨478, true, (359281/1000000)⟩⟩, ⟨.polynomial 55, [48, 75], ⟨357, true, (113063/500000)⟩⟩]
def state52 : List Endpoint := [⟨357, true, (113063/500000)⟩, ⟨478, true, (359281/1000000)⟩, ⟨349, true, (541393/1000000)⟩, ⟨134, true, (350911/500000)⟩, ⟨345, true, (23877/62500)⟩, ⟨258, true, (15771/25000)⟩, ⟨249, true, (309327/500000)⟩, ⟨248, true, (516983/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 57, [11], ⟨123, true, (32327/62500)⟩⟩, ⟨.polynomial 58, [24], ⟨134, false, (419433/500000)⟩⟩, ⟨.polynomial 58, [5], ⟨145, false, (149089/500000)⟩⟩, ⟨.polynomial 59, [7], ⟨135, false, (38623/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [89, 70, 43, 109, 67, 106, 54], ⟨267, true, (39429/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [86, 104, 107, 23, 65, 37, 110], ⟨67, true, (30591/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [87, 105, 108, 24, 5, 4], ⟨136, false, (516609/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [88, 106, 109, 25, 15, 11], ⟨456, true, (62297/500000)⟩⟩]
def state53 : List Endpoint := [⟨456, true, (62297/500000)⟩, ⟨136, false, (516609/1000000)⟩, ⟨67, true, (30591/250000)⟩, ⟨267, true, (39429/250000)⟩, ⟨135, false, (38623/62500)⟩, ⟨145, false, (149089/500000)⟩, ⟨134, false, (419433/500000)⟩, ⟨123, true, (32327/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [89, 107, 110, 26, 14, 10], ⟨469, true, (85157/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [90, 108, 111, 27, 47, 46, 102], ⟨569, true, (8999/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [90, 10, 110, 55, 9, 111], ⟨127, true, (207767/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [91, 11, 111, 56, 112, 108], ⟨157, true, (44801/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [92, 12, 112, 57, 47, 60, 102], ⟨179, true, (127481/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [92, 107, 37, 58, 21, 17, 106], ⟨457, true, (213567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [93, 108, 38, 59, 64, 47, 4], ⟨567, true, (185213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [94, 109, 39, 60, 20, 59, 51], ⟨578, true, (24529/100000)⟩⟩]
def state54 : List Endpoint := [⟨578, true, (24529/100000)⟩, ⟨567, true, (185213/1000000)⟩, ⟨457, true, (213567/1000000)⟩, ⟨179, true, (127481/1000000)⟩, ⟨157, true, (44801/250000)⟩, ⟨127, true, (207767/1000000)⟩, ⟨569, true, (8999/62500)⟩, ⟨469, true, (85157/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨578, true, (24529/100000)⟩, ⟨567, true, (185213/1000000)⟩, ⟨457, true, (213567/1000000)⟩, ⟨179, true, (127481/1000000)⟩, ⟨157, true, (44801/250000)⟩, ⟨127, true, (207767/1000000)⟩, ⟨569, true, (8999/62500)⟩, ⟨469, true, (85157/500000)⟩, ⟨456, true, (62297/500000)⟩, ⟨136, false, (516609/1000000)⟩, ⟨67, true, (30591/250000)⟩, ⟨267, true, (39429/250000)⟩, ⟨135, false, (38623/62500)⟩, ⟨145, false, (149089/500000)⟩, ⟨134, false, (419433/500000)⟩, ⟨123, true, (32327/62500)⟩, ⟨357, true, (113063/500000)⟩, ⟨478, true, (359281/1000000)⟩, ⟨349, true, (541393/1000000)⟩, ⟨134, true, (350911/500000)⟩, ⟨248, true, (516983/1000000)⟩, ⟨245, false, (158463/250000)⟩, ⟨235, true, (12213/20000)⟩, ⟨234, true, (32327/62500)⟩, ⟨56, true, (433871/1000000)⟩, ⟨48, true, (135891/250000)⟩, ⟨35, true, (158729/250000)⟩, ⟨34, true, (13977/25000)⟩, ⟨247, true, (42193/250000)⟩, ⟨146, true, (98643/500000)⟩, ⟨46, true, (115261/1000000)⟩, ⟨279, true, (191441/1000000)⟩, ⟨278, true, (30367/100000)⟩, ⟨147, true, (8587/50000)⟩, ⟨17, true, (1753/10000)⟩, ⟨78, true, (16619/62500)⟩, ⟨37, true, (56083/200000)⟩, ⟨356, true, (33279/200000)⟩, ⟨359, true, (282529/1000000)⟩, ⟨389, true, (44019/250000)⟩, ⟨138, true, (47611/250000)⟩, ⟨38, true, (96777/1000000)⟩, ⟨24, true, (44889/250000)⟩, ⟨347, true, (199771/500000)⟩, ⟨367, true, (106771/500000)⟩, ⟨256, false, (110133/200000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38, 40, 41, 44, 46, 47, 48, 49, 53, 58, 59, 62, 63, 65, 74, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 0,5, true⟩, [45, 1, 11, 76, 83, 24], ⟨57, true, (66587/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,8, false⟩, [48, 65, 12, 6, 80, 41, 72], ⟨378, true, (57337/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [54, 10, 39, 77, 86, 44, 85], ⟨26, true, (71629/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [55, 11, 40, 78, 59, 24], ⟨256, false, (548187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [18, 37, 76, 47, 27, 19], ⟨237, true, (303693/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 9, 77, 21, 89, 88, 87], ⟨27, true, (21161/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 70, 50, 78, 44, 72, 12], ⟨579, true, (136297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [58, 72, 74, 15, 34, 33, 48], ⟨36, true, (5526/15625)⟩⟩]
def state55 : List Endpoint := [⟨36, true, (5526/15625)⟩, ⟨579, true, (136297/1000000)⟩, ⟨27, true, (21161/200000)⟩, ⟨237, true, (303693/1000000)⟩, ⟨256, false, (548187/1000000)⟩, ⟨26, true, (71629/500000)⟩, ⟨378, true, (57337/500000)⟩, ⟨57, true, (66587/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 2,3, false⟩, [59, 73, 75, 16, 31, 30, 87], ⟨236, true, (6697/20000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [60, 74, 76, 17, 28, 82, 49], ⟨136, true, (51947/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [61, 75, 77, 18, 53, 26, 8], ⟨367, true, (108219/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [62, 76, 78, 19, 29, 49, 50], ⟨369, true, (148607/500000)⟩⟩, ⟨.polynomial 61, [4, 42, 87], ⟨34, true, (22477/40000)⟩⟩, ⟨.polynomial 97, [49, 12, 29], ⟨35, true, (127943/200000)⟩⟩, ⟨.polynomial 98, [13, 24, 15], ⟨56, true, (440751/1000000)⟩⟩, ⟨.polynomial 99, [14, 50, 15], ⟨58, true, (40273/62500)⟩⟩]
def state56 : List Endpoint := [⟨58, true, (40273/62500)⟩, ⟨56, true, (440751/1000000)⟩, ⟨35, true, (127943/200000)⟩, ⟨34, true, (22477/40000)⟩, ⟨369, true, (148607/500000)⟩, ⟨367, true, (108219/500000)⟩, ⟨136, true, (51947/125000)⟩, ⟨236, true, (6697/20000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 64, [50, 26, 80], ⟨16, true, (48833/125000)⟩⟩, ⟨.polynomial 0, [8, 95, 92], ⟨234, true, (10417/20000)⟩⟩, ⟨.polynomial 65, [13, 94, 34], ⟨235, true, (622819/1000000)⟩⟩, ⟨.polynomial 66, [14, 50, 89], ⟨239, true, (294067/500000)⟩⟩, ⟨.polynomial 67, [48, 96, 22], ⟨245, true, (475339/1000000)⟩⟩, ⟨.polynomial 68, [97, 32, 22], ⟨256, true, (435929/1000000)⟩⟩, ⟨.polynomial 69, [98, 54, 22], ⟨258, true, (16049/25000)⟩⟩, ⟨.polynomial 100, [98, 60, 31], ⟨345, true, (383989/1000000)⟩⟩]
def state57 : List Endpoint := [⟨345, true, (383989/1000000)⟩, ⟨258, true, (16049/25000)⟩, ⟨256, true, (435929/1000000)⟩, ⟨245, true, (475339/1000000)⟩, ⟨239, true, (294067/500000)⟩, ⟨235, true, (622819/1000000)⟩, ⟨234, true, (10417/20000)⟩, ⟨16, true, (48833/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨345, true, (383989/1000000)⟩, ⟨258, true, (16049/25000)⟩, ⟨256, true, (435929/1000000)⟩, ⟨245, true, (475339/1000000)⟩, ⟨239, true, (294067/500000)⟩, ⟨235, true, (622819/1000000)⟩, ⟨234, true, (10417/20000)⟩, ⟨16, true, (48833/125000)⟩, ⟨58, true, (40273/62500)⟩, ⟨56, true, (440751/1000000)⟩, ⟨35, true, (127943/200000)⟩, ⟨34, true, (22477/40000)⟩, ⟨369, true, (148607/500000)⟩, ⟨367, true, (108219/500000)⟩, ⟨136, true, (51947/125000)⟩, ⟨579, true, (136297/1000000)⟩, ⟨27, true, (21161/200000)⟩, ⟨256, false, (548187/1000000)⟩, ⟨26, true, (71629/500000)⟩, ⟨578, true, (24529/100000)⟩, ⟨567, true, (185213/1000000)⟩, ⟨457, true, (213567/1000000)⟩, ⟨179, true, (127481/1000000)⟩, ⟨469, true, (85157/500000)⟩, ⟨456, true, (62297/500000)⟩, ⟨67, true, (30591/250000)⟩, ⟨135, false, (38623/62500)⟩, ⟨145, false, (149089/500000)⟩, ⟨134, false, (419433/500000)⟩, ⟨123, true, (32327/62500)⟩, ⟨357, true, (113063/500000)⟩, ⟨478, true, (359281/1000000)⟩, ⟨248, true, (516983/1000000)⟩, ⟨245, false, (158463/250000)⟩, ⟨48, true, (135891/250000)⟩, ⟨247, true, (42193/250000)⟩, ⟨146, true, (98643/500000)⟩, ⟨356, true, (33279/200000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 24, 25, 26, 27, 31, 32, 34, 36, 37, 38, 39, 40, 41, 44, 45, 49, 52, 53, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 70, [67, 13, 60], ⟨347, true, (201219/500000)⟩⟩, ⟨.polynomial 71, [68, 13, 24], ⟨349, true, (35033/62500)⟩⟩, ⟨.polynomial 72, [66, 64, 24], ⟨139, true, (313481/1000000)⟩⟩, ⟨.polynomial 1, [27, 62, 60], ⟨458, true, (155297/500000)⟩⟩, ⟨.polynomial 118, [80, 7, 79, 10, 52], ⟨24, true, (7333/40000)⟩⟩, ⟨.polynomial 75, [11, 69, 34, 4, 33], ⟨237, true, (7647/25000)⟩⟩, ⟨.polynomial 125, [53, 32, 11, 3, 35], ⟨359, false, (515149/1000000)⟩⟩, ⟨.polynomial 109, [12, 70, 78, 44, 49], ⟨358, true, (41009/250000)⟩⟩]
def state58 : List Endpoint := [⟨358, true, (41009/250000)⟩, ⟨359, false, (515149/1000000)⟩, ⟨237, true, (7647/25000)⟩, ⟨24, true, (7333/40000)⟩, ⟨458, true, (155297/500000)⟩, ⟨139, true, (313481/1000000)⟩, ⟨349, true, (35033/62500)⟩, ⟨347, true, (201219/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 76, [37, 71, 79, 22, 50], ⟨138, true, (96941/500000)⟩⟩, ⟨.polynomial 77, [80, 21, 13, 72, 51], ⟨389, true, (184017/1000000)⟩⟩, ⟨.polynomial 120, [13, 77, 80, 10, 59], ⟨456, true, (126163/1000000)⟩⟩, ⟨.polynomial 112, [86, 31, 20, 79, 28], ⟨57, true, (134943/1000000)⟩⟩, ⟨.polynomial 8, [15, 70, 81, 73, 39], ⟨259, true, (32703/125000)⟩⟩, ⟨.polynomial 10, [13, 71, 78, 74, 40], ⟨359, true, (146563/500000)⟩⟩, ⟨.polynomial 10, [14, 72, 79, 75, 7], ⟨145, true, (169667/1000000)⟩⟩, ⟨.polynomial 121, [7, 76, 1, 11, 59], ⟨589, true, (239401/1000000)⟩⟩]
def state59 : List Endpoint := [⟨589, true, (239401/1000000)⟩, ⟨145, true, (169667/1000000)⟩, ⟨359, true, (146563/500000)⟩, ⟨259, true, (32703/125000)⟩, ⟨57, true, (134943/1000000)⟩, ⟨456, true, (126163/1000000)⟩, ⟨389, true, (184017/1000000)⟩, ⟨138, true, (96941/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 81, [90, 13, 88, 45, 70], ⟨129, true, (118659/1000000)⟩⟩, ⟨.polynomial 82, [74, 23, 80, 20, 9, 87, 63], ⟨356, true, (42593/250000)⟩⟩, ⟨.polynomial 20, [29, 86, 17, 93, 91, 23, 51], ⟨37, true, (286899/1000000)⟩⟩, ⟨.polynomial 84, [92, 20, 50, 94, 53, 87, 52], ⟨78, true, (274887/1000000)⟩⟩, ⟨.polynomial 85, [27, 88, 76, 95, 45, 89, 37], ⟨17, true, (22203/125000)⟩⟩, ⟨.polynomial 86, [20, 8, 83, 24, 19, 89, 69], ⟨479, true, (67467/250000)⟩⟩, ⟨.polynomial 87, [58, 90, 78, 25, 82, 91, 39], ⟨147, true, (5493/31250)⟩⟩, ⟨.polynomial 102, [32, 89, 80, 34, 31, 90, 67], ⟨68, true, (172487/500000)⟩⟩]
def state60 : List Endpoint := [⟨68, true, (172487/500000)⟩, ⟨147, true, (5493/31250)⟩, ⟨479, true, (67467/250000)⟩, ⟨17, true, (22203/125000)⟩, ⟨78, true, (274887/1000000)⟩, ⟨37, true, (286899/1000000)⟩, ⟨356, true, (42593/250000)⟩, ⟨129, true, (118659/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 122, [27, 15, 20, 53, 56, 89, 52], ⟨258, true, (25757/40000)⟩⟩, ⟨.polynomial 113, [60, 16, 56, 54, 57, 89, 53], ⟨278, true, (317849/1000000)⟩⟩, ⟨.polynomial 104, [94, 23, 41, 55, 13, 90, 52], ⟨279, true, (50157/250000)⟩⟩, ⟨.polynomial 28, [103, 16, 37, 97, 102, 94, 75], ⟨46, true, (1836/15625)⟩⟩, ⟨.polynomial 106, [93, 98, 97, 95, 57, 17, 76], ⟨146, true, (201779/1000000)⟩⟩, ⟨.polynomial 91, [87, 96, 26, 18, 15, 0, 55], ⟨469, true, (173707/1000000)⟩⟩, ⟨.polynomial 92, [106, 51, 35, 103, 105, 29, 85], ⟨247, true, (172051/1000000)⟩⟩, ⟨.polynomial 107, [42, 88, 98, 39, 3, 23, 74], ⟨36, true, (181481/500000)⟩⟩]
def state61 : List Endpoint := [⟨36, true, (181481/500000)⟩, ⟨247, true, (172051/1000000)⟩, ⟨469, true, (173707/1000000)⟩, ⟨146, true, (201779/1000000)⟩, ⟨46, true, (1836/15625)⟩, ⟨279, true, (50157/250000)⟩, ⟨278, true, (317849/1000000)⟩, ⟨258, true, (25757/40000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 94, [38, 89, 99, 7, 102, 24, 75], ⟨236, true, (341203/1000000)⟩⟩, ⟨.polynomial 114, [39, 90, 36, 96, 38, 92, 77], ⟨268, true, (169551/500000)⟩⟩, ⟨.polynomial 34, [55, 97, 64, 93, 33, 91, 78], ⟨678, true, (2756/15625)⟩⟩, ⟨.polynomial 36, [3, 7, 102], ⟨34, true, (286733/500000)⟩⟩, ⟨.polynomial 39, [8, 12, 95], ⟨48, true, (277739/500000)⟩⟩, ⟨.polynomial 123, [25, 62, 57], ⟨56, true, (11063/25000)⟩⟩, ⟨.polynomial 40, [5, 108, 105], ⟨234, true, (527203/1000000)⟩⟩, ⟨.polynomial 115, [109, 56, 80], ⟨245, false, (315687/500000)⟩⟩]
def state62 : List Endpoint := [⟨245, false, (315687/500000)⟩, ⟨234, true, (527203/1000000)⟩, ⟨56, true, (11063/25000)⟩, ⟨48, true, (277739/500000)⟩, ⟨34, true, (286733/500000)⟩, ⟨678, true, (2756/15625)⟩, ⟨268, true, (169551/500000)⟩, ⟨236, true, (341203/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨245, false, (315687/500000)⟩, ⟨234, true, (527203/1000000)⟩, ⟨56, true, (11063/25000)⟩, ⟨48, true, (277739/500000)⟩, ⟨34, true, (286733/500000)⟩, ⟨678, true, (2756/15625)⟩, ⟨268, true, (169551/500000)⟩, ⟨236, true, (341203/1000000)⟩, ⟨247, true, (172051/1000000)⟩, ⟨469, true, (173707/1000000)⟩, ⟨146, true, (201779/1000000)⟩, ⟨279, true, (50157/250000)⟩, ⟨278, true, (317849/1000000)⟩, ⟨147, true, (5493/31250)⟩, ⟨479, true, (67467/250000)⟩, ⟨17, true, (22203/125000)⟩, ⟨78, true, (274887/1000000)⟩, ⟨37, true, (286899/1000000)⟩, ⟨356, true, (42593/250000)⟩, ⟨129, true, (118659/1000000)⟩, ⟨589, true, (239401/1000000)⟩, ⟨145, true, (169667/1000000)⟩, ⟨359, true, (146563/500000)⟩, ⟨259, true, (32703/125000)⟩, ⟨57, true, (134943/1000000)⟩, ⟨456, true, (126163/1000000)⟩, ⟨389, true, (184017/1000000)⟩, ⟨138, true, (96941/500000)⟩, ⟨358, true, (41009/250000)⟩, ⟨237, true, (7647/25000)⟩, ⟨24, true, (7333/40000)⟩, ⟨139, true, (313481/1000000)⟩, ⟨347, true, (201219/500000)⟩, ⟨256, true, (435929/1000000)⟩, ⟨369, true, (148607/500000)⟩, ⟨367, true, (108219/500000)⟩, ⟨136, true, (51947/125000)⟩, ⟨27, true, (21161/200000)⟩, ⟨256, false, (548187/1000000)⟩, ⟨26, true, (71629/500000)⟩, ⟨578, true, (24529/100000)⟩, ⟨457, true, (213567/1000000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨45, false, (636531451313/1000000000000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 39, 42, 52, 53, 54, 56, 57, 58, 59, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 96, [8, 72, 41], ⟨245, true, (239309/500000)⟩⟩, ⟨.polynomial 41, [75, 7, 64], ⟨248, true, (262551/500000)⟩⟩, ⟨.polynomial 42, [10, 13, 16], ⟨249, true, (642547/1000000)⟩⟩, ⟨.polynomial 116, [75, 15, 43], ⟨258, true, (656139/1000000)⟩⟩, ⟨.polynomial 44, [75, 22, 29], ⟨345, true, (77907/200000)⟩⟩, ⟨.polynomial 124, [76, 41, 15], ⟨134, true, (142071/200000)⟩⟩, ⟨.polynomial 46, [77, 40, 15], ⟨349, true, (563921/1000000)⟩⟩, ⟨.polynomial 49, [71, 70, 12], ⟨478, true, (22649/62500)⟩⟩]
def state63 : List Endpoint := [⟨478, true, (22649/62500)⟩, ⟨349, true, (563921/1000000)⟩, ⟨134, true, (142071/200000)⟩, ⟨345, true, (77907/200000)⟩, ⟨258, true, (656139/1000000)⟩, ⟨249, true, (642547/1000000)⟩, ⟨248, true, (262551/500000)⟩, ⟨245, true, (239309/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 55, [40, 56], ⟨357, true, (45553/200000)⟩⟩, ⟨.polynomial 57, [10], ⟨123, true, (527203/1000000)⟩⟩, ⟨.polynomial 58, [31], ⟨134, false, (830333/1000000)⟩⟩, ⟨.polynomial 58, [5], ⟨145, false, (57929/200000)⟩⟩, ⟨.polynomial 59, [7], ⟨135, false, (122093/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [70, 54, 37, 90, 52, 87, 46], ⟨267, true, (31993/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 85, 88, 21, 51, 31, 91], ⟨67, true, (123347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [68, 86, 89, 22, 5, 4], ⟨136, false, (509117/1000000)⟩⟩]
def state64 : List Endpoint := [⟨136, false, (509117/1000000)⟩, ⟨67, true, (123347/1000000)⟩, ⟨267, true, (31993/200000)⟩, ⟨135, false, (122093/200000)⟩, ⟨145, false, (57929/200000)⟩, ⟨134, false, (830333/1000000)⟩, ⟨123, true, (527203/1000000)⟩, ⟨357, true, (45553/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [69, 87, 90, 23, 15, 11], ⟨456, true, (127459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [70, 88, 91, 24, 14, 10], ⟨469, true, (177129/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [71, 89, 92, 25, 41, 40, 83], ⟨569, true, (73569/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [71, 10, 91, 48, 9, 92], ⟨127, true, (214441/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [72, 11, 92, 49, 93, 89], ⟨157, true, (180001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [73, 12, 93, 50, 40, 52, 83], ⟨179, true, (128267/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [73, 88, 33, 51, 21, 17, 87], ⟨457, true, (220631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [74, 89, 34, 52, 56, 41, 4], ⟨567, true, (7573/40000)⟩⟩]
def state65 : List Endpoint := [⟨567, true, (7573/40000)⟩, ⟨457, true, (220631/1000000)⟩, ⟨179, true, (128267/1000000)⟩, ⟨157, true, (180001/1000000)⟩, ⟨127, true, (214441/1000000)⟩, ⟨569, true, (73569/500000)⟩, ⟨469, true, (177129/1000000)⟩, ⟨456, true, (127459/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [75, 90, 35, 53, 20, 52, 44], ⟨578, true, (256147/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,5, true⟩, [63, 1, 11, 97, 104, 27], ⟨57, true, (136579/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,8, false⟩, [69, 86, 12, 6, 101, 53, 93], ⟨378, true, (57879/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [75, 10, 45, 98, 107, 57, 106], ⟨26, true, (3637/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [76, 11, 46, 99, 80, 28], ⟨256, false, (546221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [18, 42, 97, 61, 30, 19], ⟨237, true, (39321/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 9, 98, 21, 110, 109, 108], ⟨27, true, (52981/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 91, 66, 99, 53, 93, 12], ⟨579, true, (69723/500000)⟩⟩]
def state66 : List Endpoint := [⟨579, true, (69723/500000)⟩, ⟨27, true, (52981/500000)⟩, ⟨237, true, (39321/125000)⟩, ⟨256, false, (546221/1000000)⟩, ⟨26, true, (3637/25000)⟩, ⟨378, true, (57879/500000)⟩, ⟨57, true, (136579/1000000)⟩, ⟨578, true, (256147/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨579, true, (69723/500000)⟩, ⟨27, true, (52981/500000)⟩, ⟨237, true, (39321/125000)⟩, ⟨256, false, (546221/1000000)⟩, ⟨26, true, (3637/25000)⟩, ⟨378, true, (57879/500000)⟩, ⟨57, true, (136579/1000000)⟩, ⟨578, true, (256147/1000000)⟩, ⟨567, true, (7573/40000)⟩, ⟨457, true, (220631/1000000)⟩, ⟨179, true, (128267/1000000)⟩, ⟨469, true, (177129/1000000)⟩, ⟨456, true, (127459/1000000)⟩, ⟨67, true, (123347/1000000)⟩, ⟨267, true, (31993/200000)⟩, ⟨135, false, (122093/200000)⟩, ⟨145, false, (57929/200000)⟩, ⟨134, false, (830333/1000000)⟩, ⟨123, true, (527203/1000000)⟩, ⟨357, true, (45553/200000)⟩, ⟨478, true, (22649/62500)⟩, ⟨349, true, (563921/1000000)⟩, ⟨134, true, (142071/200000)⟩, ⟨248, true, (262551/500000)⟩, ⟨245, false, (315687/500000)⟩, ⟨234, true, (527203/1000000)⟩, ⟨48, true, (277739/500000)⟩, ⟨34, true, (286733/500000)⟩, ⟨247, true, (172051/1000000)⟩, ⟨146, true, (201779/1000000)⟩, ⟨279, true, (50157/250000)⟩, ⟨278, true, (317849/1000000)⟩, ⟨17, true, (22203/125000)⟩, ⟨78, true, (274887/1000000)⟩, ⟨37, true, (286899/1000000)⟩, ⟨356, true, (42593/250000)⟩, ⟨359, true, (146563/500000)⟩, ⟨389, true, (184017/1000000)⟩, ⟨138, true, (96941/500000)⟩, ⟨347, true, (201219/500000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 32, 33, 35, 36, 40, 42, 43, 44, 47, 48, 49, 50, 54, 58, 59, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [45, 58, 60, 12, 22, 66, 38], ⟨136, true, (419439/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [46, 59, 61, 13, 40, 20, 6], ⟨367, true, (21813/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [47, 60, 62, 14, 23, 38, 39], ⟨369, true, (154791/500000)⟩⟩, ⟨.polynomial 97, [37, 9, 22], ⟨35, true, (651243/1000000)⟩⟩, ⟨.polynomial 98, [10, 17, 12], ⟨56, true, (449251/1000000)⟩⟩, ⟨.polynomial 99, [11, 38, 12], ⟨58, true, (667613/1000000)⟩⟩, ⟨.polynomial 64, [38, 19, 63], ⟨16, true, (393971/1000000)⟩⟩, ⟨.polynomial 65, [9, 76, 26], ⟨235, true, (635333/1000000)⟩⟩]
def state67 : List Endpoint := [⟨235, true, (635333/1000000)⟩, ⟨16, true, (393971/1000000)⟩, ⟨58, true, (667613/1000000)⟩, ⟨56, true, (449251/1000000)⟩, ⟨35, true, (651243/1000000)⟩, ⟨369, true, (154791/500000)⟩, ⟨367, true, (21813/100000)⟩, ⟨136, true, (419439/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 66, [10, 38, 71], ⟨239, true, (152049/250000)⟩⟩, ⟨.polynomial 67, [37, 78, 18], ⟨245, true, (242841/500000)⟩⟩, ⟨.polynomial 68, [79, 24, 18], ⟨256, true, (44229/100000)⟩⟩, ⟨.polynomial 69, [80, 42, 18], ⟨258, true, (166749/250000)⟩⟩, ⟨.polynomial 100, [80, 47, 24], ⟨345, true, (390831/1000000)⟩⟩, ⟨.polynomial 70, [81, 11, 74], ⟨347, true, (40413/100000)⟩⟩, ⟨.polynomial 71, [82, 11, 25], ⟨349, true, (579711/1000000)⟩⟩, ⟨.polynomial 72, [80, 78, 25], ⟨139, true, (314267/1000000)⟩⟩]
def state68 : List Endpoint := [⟨139, true, (314267/1000000)⟩, ⟨349, true, (579711/1000000)⟩, ⟨347, true, (40413/100000)⟩, ⟨345, true, (390831/1000000)⟩, ⟨258, true, (166749/250000)⟩, ⟨256, true, (44229/100000)⟩, ⟨245, true, (242841/500000)⟩, ⟨239, true, (152049/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 1, [28, 76, 74], ⟨458, true, (313459/1000000)⟩⟩, ⟨.polynomial 118, [94, 7, 93, 42, 67], ⟨24, true, (186127/1000000)⟩⟩, ⟨.polynomial 75, [43, 83, 36, 4, 35], ⟨237, true, (157821/500000)⟩⟩, ⟨.polynomial 125, [68, 34, 11, 3, 37], ⟨359, false, (97277/200000)⟩⟩, ⟨.polynomial 109, [12, 84, 92, 55, 64], ⟨358, true, (167463/1000000)⟩⟩, ⟨.polynomial 76, [39, 85, 93, 20, 65], ⟨138, true, (196757/1000000)⟩⟩, ⟨.polynomial 77, [94, 19, 13, 86, 66], ⟨389, true, (95379/500000)⟩⟩, ⟨.polynomial 120, [13, 91, 94, 10, 74], ⟨456, true, (64343/500000)⟩⟩]
def state69 : List Endpoint := [⟨456, true, (64343/500000)⟩, ⟨389, true, (95379/500000)⟩, ⟨138, true, (196757/1000000)⟩, ⟨358, true, (167463/1000000)⟩, ⟨359, false, (97277/200000)⟩, ⟨237, true, (157821/500000)⟩, ⟨24, true, (186127/1000000)⟩, ⟨458, true, (313459/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 112, [100, 32, 19, 93, 27], ⟨57, true, (138217/1000000)⟩⟩, ⟨.polynomial 8, [15, 84, 95, 87, 41], ⟨259, true, (68163/250000)⟩⟩, ⟨.polynomial 10, [13, 85, 92, 88, 42], ⟨359, true, (303959/1000000)⟩⟩, ⟨.polynomial 10, [14, 86, 93, 89, 7], ⟨145, true, (181009/1000000)⟩⟩, ⟨.polynomial 121, [7, 90, 1, 11, 74], ⟨589, true, (249657/1000000)⟩⟩, ⟨.polynomial 81, [104, 13, 102, 47, 84], ⟨129, true, (24039/200000)⟩⟩, ⟨.polynomial 126, [89, 64, 14, 5, 3, 62, 45], ⟨79, true, (101651/500000)⟩⟩, ⟨.polynomial 82, [89, 56, 95, 21, 10, 102, 79], ⟨356, true, (173327/1000000)⟩⟩]
def state70 : List Endpoint := [⟨356, true, (173327/1000000)⟩, ⟨79, true, (101651/500000)⟩, ⟨129, true, (24039/200000)⟩, ⟨589, true, (249657/1000000)⟩, ⟨145, true, (181009/1000000)⟩, ⟨359, true, (303959/1000000)⟩, ⟨259, true, (68163/250000)⟩, ⟨57, true, (138217/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 20, [59, 101, 18, 108, 106, 24, 56], ⟨37, true, (58409/200000)⟩⟩, ⟨.polynomial 84, [107, 21, 53, 109, 59, 102, 57], ⟨78, true, (70571/250000)⟩⟩, ⟨.polynomial 85, [27, 103, 91, 110, 47, 104, 37], ⟨17, true, (179481/1000000)⟩⟩, ⟨.polynomial 86, [21, 9, 98, 25, 20, 104, 85], ⟨479, true, (280101/1000000)⟩⟩, ⟨.polynomial 87, [65, 105, 93, 26, 97, 106, 39], ⟨147, true, (89467/500000)⟩⟩, ⟨.polynomial 102, [32, 104, 95, 64, 31, 105, 83], ⟨68, true, (8851/25000)⟩⟩, ⟨.polynomial 113, [66, 16, 58, 56, 61, 103, 55], ⟨278, true, (32967/100000)⟩⟩, ⟨.polynomial 104, [108, 23, 39, 57, 13, 104, 54], ⟨279, true, (209839/1000000)⟩⟩]
def state71 : List Endpoint := [⟨279, true, (209839/1000000)⟩, ⟨278, true, (32967/100000)⟩, ⟨68, true, (8851/25000)⟩, ⟨147, true, (89467/500000)⟩, ⟨479, true, (280101/1000000)⟩, ⟨17, true, (179481/1000000)⟩, ⟨78, true, (70571/250000)⟩, ⟨37, true, (58409/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨279, true, (209839/1000000)⟩, ⟨278, true, (32967/100000)⟩, ⟨68, true, (8851/25000)⟩, ⟨147, true, (89467/500000)⟩, ⟨479, true, (280101/1000000)⟩, ⟨17, true, (179481/1000000)⟩, ⟨78, true, (70571/250000)⟩, ⟨37, true, (58409/200000)⟩, ⟨356, true, (173327/1000000)⟩, ⟨79, true, (101651/500000)⟩, ⟨129, true, (24039/200000)⟩, ⟨589, true, (249657/1000000)⟩, ⟨145, true, (181009/1000000)⟩, ⟨359, true, (303959/1000000)⟩, ⟨259, true, (68163/250000)⟩, ⟨57, true, (138217/1000000)⟩, ⟨456, true, (64343/500000)⟩, ⟨389, true, (95379/500000)⟩, ⟨138, true, (196757/1000000)⟩, ⟨358, true, (167463/1000000)⟩, ⟨237, true, (157821/500000)⟩, ⟨24, true, (186127/1000000)⟩, ⟨139, true, (314267/1000000)⟩, ⟨347, true, (40413/100000)⟩, ⟨258, true, (166749/250000)⟩, ⟨256, true, (44229/100000)⟩, ⟨245, true, (242841/500000)⟩, ⟨235, true, (635333/1000000)⟩, ⟨58, true, (667613/1000000)⟩, ⟨35, true, (651243/1000000)⟩, ⟨369, true, (154791/500000)⟩, ⟨367, true, (21813/100000)⟩, ⟨136, true, (419439/1000000)⟩, ⟨27, true, (52981/500000)⟩, ⟨256, false, (546221/1000000)⟩, ⟨26, true, (3637/25000)⟩, ⟨578, true, (256147/1000000)⟩, ⟨567, true, (7573/40000)⟩, ⟨457, true, (220631/1000000)⟩, ⟨67, true, (123347/1000000)⟩, ⟨267, true, (31993/200000)⟩, ⟨135, false, (122093/200000)⟩, ⟨123, true, (527203/1000000)⟩, ⟨357, true, (45553/200000)⟩, ⟨234, true, (527203/1000000)⟩, ⟨34, true, (286733/500000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨456, false, (176187/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 28, 29, 30, 32, 34, 36, 37, 38, 39, 41, 43, 44, 47, 48, 49, 53, 54, 55, 58, 59, 65, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 28, [83, 16, 29, 77, 82, 74, 56], ⟨46, true, (119253/1000000)⟩⟩, ⟨.polynomial 106, [73, 78, 77, 75, 43, 17, 57], ⟨146, true, (205243/1000000)⟩⟩, ⟨.polynomial 91, [67, 76, 24, 18, 15, 0, 43], ⟨469, true, (11413/62500)⟩⟩, ⟨.polynomial 92, [86, 41, 30, 83, 85, 26, 65], ⟨247, true, (87247/500000)⟩⟩, ⟨.polynomial 107, [49, 68, 78, 32, 3, 23, 55], ⟨36, true, (74763/200000)⟩⟩, ⟨.polynomial 94, [49, 69, 79, 29, 82, 24, 56], ⟨236, true, (349639/1000000)⟩⟩, ⟨.polynomial 127, [71, 37, 28, 43, 19, 69, 47], ⟨679, true, (177/1000)⟩⟩, ⟨.polynomial 114, [51, 71, 33, 77, 34, 73, 59], ⟨268, true, (17261/50000)⟩⟩]
def state72 : List Endpoint := [⟨268, true, (17261/50000)⟩, ⟨679, true, (177/1000)⟩, ⟨236, true, (349639/1000000)⟩, ⟨36, true, (74763/200000)⟩, ⟨247, true, (87247/500000)⟩, ⟨469, true, (11413/62500)⟩, ⟨146, true, (205243/1000000)⟩, ⟨46, true, (119253/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 34, [46, 78, 51, 74, 31, 72, 60], ⟨678, true, (89281/500000)⟩⟩, ⟨.polynomial 36, [4, 8, 83], ⟨34, true, (146517/250000)⟩⟩, ⟨.polynomial 123, [25, 49, 47], ⟨56, true, (450889/1000000)⟩⟩, ⟨.polynomial 128, [16, 50, 74], ⟨16, true, (98957/250000)⟩⟩, ⟨.polynomial 40, [6, 89, 86], ⟨234, true, (535639/1000000)⟩⟩, ⟨.polynomial 115, [90, 47, 62], ⟨245, false, (19669/31250)⟩⟩, ⟨.polynomial 96, [10, 89, 52], ⟨245, true, (781/1600)⟩⟩, ⟨.polynomial 42, [11, 15, 19], ⟨249, true, (332217/500000)⟩⟩]
def state73 : List Endpoint := [⟨249, true, (332217/500000)⟩, ⟨245, true, (781/1600)⟩, ⟨245, false, (19669/31250)⟩, ⟨234, true, (535639/1000000)⟩, ⟨16, true, (98957/250000)⟩, ⟨56, true, (450889/1000000)⟩, ⟨34, true, (146517/250000)⟩, ⟨678, true, (89281/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 116, [91, 17, 52], ⟨258, true, (678817/1000000)⟩⟩, ⟨.polynomial 129, [57, 17, 10], ⟨269, true, (136701/250000)⟩⟩, ⟨.polynomial 44, [92, 26, 34], ⟨345, true, (395013/1000000)⟩⟩, ⟨.polynomial 124, [93, 51, 17], ⟨134, true, (358841/500000)⟩⟩, ⟨.polynomial 46, [94, 50, 17], ⟨349, true, (58519/100000)⟩⟩, ⟨.polynomial 130, [37, 87, 85], ⟨458, true, (157343/500000)⟩⟩, ⟨.polynomial 55, [45, 74], ⟨357, true, (228723/1000000)⟩⟩, ⟨.polynomial 57, [10], ⟨123, true, (535639/1000000)⟩⟩]
def state74 : List Endpoint := [⟨123, true, (535639/1000000)⟩, ⟨357, true, (228723/1000000)⟩, ⟨458, true, (157343/500000)⟩, ⟨349, true, (58519/100000)⟩, ⟨134, true, (358841/500000)⟩, ⟨345, true, (395013/1000000)⟩, ⟨269, true, (136701/250000)⟩, ⟨258, true, (678817/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 58, [36], ⟨134, false, (818991/1000000)⟩⟩, ⟨.polynomial 58, [5], ⟨145, false, (141159/500000)⟩⟩, ⟨.polynomial 59, [7], ⟨135, false, (604987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [86, 31, 36, 107, 62, 104, 9], ⟨267, true, (162231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [85, 102, 105, 22, 61, 35, 108], ⟨67, true, (62063/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [86, 103, 106, 23, 5, 4], ⟨136, false, (499867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [87, 104, 107, 24, 15, 11], ⟨456, true, (129659/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [88, 105, 108, 25, 15, 10], ⟨469, true, (36693/200000)⟩⟩]
def state75 : List Endpoint := [⟨469, true, (36693/200000)⟩, ⟨456, true, (129659/1000000)⟩, ⟨136, false, (499867/1000000)⟩, ⟨67, true, (62063/500000)⟩, ⟨267, true, (162231/1000000)⟩, ⟨135, false, (604987/1000000)⟩, ⟨145, false, (141159/500000)⟩, ⟨134, false, (818991/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [89, 106, 109, 26, 46, 45, 100], ⟨569, true, (37587/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [89, 10, 108, 53, 9, 109], ⟨127, true, (2753/12500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [90, 11, 109, 54, 110, 106], ⟨157, true, (180467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [91, 12, 110, 55, 45, 57, 100], ⟨179, true, (32217/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [91, 105, 36, 56, 21, 17, 104], ⟨457, true, (227009/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [92, 106, 37, 57, 62, 45, 4], ⟨567, true, (96571/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [93, 107, 38, 58, 21, 57, 49], ⟨578, true, (265841/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,5, true⟩, [73, 1, 11, 114, 121, 28], ⟨57, true, (6987/50000)⟩⟩]
def state76 : List Endpoint := [⟨57, true, (6987/50000)⟩, ⟨578, true, (265841/1000000)⟩, ⟨567, true, (96571/500000)⟩, ⟨457, true, (227009/1000000)⟩, ⟨179, true, (32217/250000)⟩, ⟨157, true, (180467/1000000)⟩, ⟨127, true, (2753/12500)⟩, ⟨569, true, (37587/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨57, true, (6987/50000)⟩, ⟨578, true, (265841/1000000)⟩, ⟨567, true, (96571/500000)⟩, ⟨457, true, (227009/1000000)⟩, ⟨179, true, (32217/250000)⟩, ⟨157, true, (180467/1000000)⟩, ⟨127, true, (2753/12500)⟩, ⟨569, true, (37587/250000)⟩, ⟨469, true, (36693/200000)⟩, ⟨456, true, (129659/1000000)⟩, ⟨136, false, (499867/1000000)⟩, ⟨67, true, (62063/500000)⟩, ⟨267, true, (162231/1000000)⟩, ⟨135, false, (604987/1000000)⟩, ⟨145, false, (141159/500000)⟩, ⟨134, false, (818991/1000000)⟩, ⟨123, true, (535639/1000000)⟩, ⟨357, true, (228723/1000000)⟩, ⟨458, true, (157343/500000)⟩, ⟨349, true, (58519/100000)⟩, ⟨134, true, (358841/500000)⟩, ⟨245, false, (19669/31250)⟩, ⟨234, true, (535639/1000000)⟩, ⟨16, true, (98957/250000)⟩, ⟨34, true, (146517/250000)⟩, ⟨678, true, (89281/500000)⟩, ⟨268, true, (17261/50000)⟩, ⟨679, true, (177/1000)⟩, ⟨247, true, (87247/500000)⟩, ⟨146, true, (205243/1000000)⟩, ⟨46, true, (119253/1000000)⟩, ⟨279, true, (209839/1000000)⟩, ⟨278, true, (32967/100000)⟩, ⟨68, true, (8851/25000)⟩, ⟨147, true, (89467/500000)⟩, ⟨78, true, (70571/250000)⟩, ⟨37, true, (58409/200000)⟩, ⟨356, true, (173327/1000000)⟩, ⟨359, true, (303959/1000000)⟩, ⟨389, true, (95379/500000)⟩, ⟨138, true, (196757/1000000)⟩, ⟨24, true, (186127/1000000)⟩, ⟨347, true, (40413/100000)⟩, ⟨367, true, (21813/100000)⟩, ⟨136, true, (419439/1000000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 28, 30, 31, 32, 33, 36, 38, 39, 40, 41, 42, 43, 46, 47, 48, 53, 57, 58, 61, 63, 71, 72, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 3,8, false⟩, [46, 61, 12, 6, 75, 40, 67], ⟨378, true, (58369/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [46, 28, 32, 13, 79, 24, 77], ⟨17, true, (180273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [52, 11, 39, 73, 82, 43, 81], ⟨26, true, (5887/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [53, 12, 40, 74, 57, 24], ⟨256, false, (136171/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,8, true⟩, [54, 13, 41, 75, 74, 22], ⟨468, true, (23267/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [20, 34, 49, 76, 55, 74], ⟨356, false, (27401/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [21, 40, 74, 48, 28, 22], ⟨237, true, (162567/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 12, 75, 24, 87, 86, 85], ⟨27, true, (663/6250)⟩⟩]
def state77 : List Endpoint := [⟨27, true, (663/6250)⟩, ⟨237, true, (162567/500000)⟩, ⟨356, false, (27401/125000)⟩, ⟨468, true, (23267/250000)⟩, ⟨256, false, (136171/250000)⟩, ⟨26, true, (5887/40000)⟩, ⟨17, true, (180273/1000000)⟩, ⟨378, true, (58369/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 69, 51, 76, 46, 71, 15], ⟨579, true, (71459/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [58, 71, 4, 18, 29, 78, 49], ⟨136, true, (211393/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [59, 72, 5, 19, 52, 27, 9], ⟨367, true, (54827/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [60, 73, 6, 20, 30, 49, 50], ⟨369, true, (160563/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 4,5, true⟩, [61, 74, 7, 21, 61], ⟨456, false, (176119/1000000)⟩⟩, ⟨.polynomial 97, [49, 13, 30], ⟨35, true, (165127/250000)⟩⟩, ⟨.polynomial 131, [44, 47, 9], ⟨48, true, (566361/1000000)⟩⟩, ⟨.polynomial 98, [15, 26, 17], ⟨56, true, (28563/62500)⟩⟩]
def state78 : List Endpoint := [⟨56, true, (28563/62500)⟩, ⟨48, true, (566361/1000000)⟩, ⟨35, true, (165127/250000)⟩, ⟨456, false, (176119/1000000)⟩, ⟨369, true, (160563/500000)⟩, ⟨367, true, (54827/250000)⟩, ⟨136, true, (211393/500000)⟩, ⟨579, true, (71459/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 99, [16, 51, 17], ⟨58, true, (137573/200000)⟩⟩, ⟨.polynomial 64, [15, 28, 78], ⟨16, true, (397399/1000000)⟩⟩, ⟨.polynomial 65, [11, 90, 35], ⟨235, true, (646857/1000000)⟩⟩, ⟨.polynomial 66, [12, 50, 85], ⟨239, true, (627973/1000000)⟩⟩, ⟨.polynomial 67, [48, 92, 23], ⟨245, true, (494503/1000000)⟩⟩, ⟨.polynomial 132, [95, 47, 16], ⟨248, true, (66411/125000)⟩⟩, ⟨.polynomial 68, [94, 34, 24], ⟨256, true, (448373/1000000)⟩⟩, ⟨.polynomial 69, [95, 55, 24], ⟨258, true, (688511/1000000)⟩⟩]
def state79 : List Endpoint := [⟨258, true, (688511/1000000)⟩, ⟨256, true, (448373/1000000)⟩, ⟨248, true, (66411/125000)⟩, ⟨245, true, (494503/1000000)⟩, ⟨239, true, (627973/1000000)⟩, ⟨235, true, (646857/1000000)⟩, ⟨16, true, (397399/1000000)⟩, ⟨58, true, (137573/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 100, [95, 61, 33], ⟨345, true, (197993/500000)⟩⟩, ⟨.polynomial 117, [96, 15, 54], ⟨134, true, (721029/1000000)⟩⟩, ⟨.polynomial 70, [97, 15, 90], ⟨347, true, (101327/250000)⟩⟩, ⟨.polynomial 71, [98, 15, 35], ⟨349, true, (597591/1000000)⟩⟩, ⟨.polynomial 72, [96, 94, 32], ⟨139, true, (78717/250000)⟩⟩, ⟨.polynomial 1, [38, 24, 91], ⟨458, true, (315727/1000000)⟩⟩, ⟨.polynomial 73, [94, 25, 55], ⟨478, true, (36463/100000)⟩⟩, ⟨.polynomial 118, [111, 10, 110, 53, 85], ⟨24, true, (37847/200000)⟩⟩]
def state80 : List Endpoint := [⟨24, true, (37847/200000)⟩, ⟨478, true, (36463/100000)⟩, ⟨458, true, (315727/1000000)⟩, ⟨139, true, (78717/250000)⟩, ⟨349, true, (597591/1000000)⟩, ⟨347, true, (101327/250000)⟩, ⟨134, true, (721029/1000000)⟩, ⟨345, true, (197993/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 75, [54, 100, 48, 5, 47], ⟨237, true, (20369/62500)⟩⟩, ⟨.polynomial 125, [86, 46, 14, 4, 49], ⟨359, false, (463597/1000000)⟩⟩, ⟨.polynomial 76, [50, 101, 109, 24, 82], ⟨138, true, (99603/500000)⟩⟩, ⟨.polynomial 77, [110, 23, 15, 102, 83], ⟨389, true, (49317/250000)⟩⟩, ⟨.polynomial 78, [105, 103, 73, 1, 46], ⟨358, true, (172487/1000000)⟩⟩, ⟨.polynomial 120, [16, 108, 111, 12, 92], ⟨456, true, (65369/500000)⟩⟩, ⟨.polynomial 112, [117, 40, 22, 110, 34], ⟨57, true, (7059/50000)⟩⟩, ⟨.polynomial 8, [18, 102, 112, 104, 53], ⟨259, true, (141317/500000)⟩⟩]
def state81 : List Endpoint := [⟨259, true, (141317/500000)⟩, ⟨57, true, (7059/50000)⟩, ⟨456, true, (65369/500000)⟩, ⟨358, true, (172487/1000000)⟩, ⟨389, true, (49317/250000)⟩, ⟨138, true, (99603/500000)⟩, ⟨359, false, (463597/1000000)⟩, ⟨237, true, (20369/62500)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨259, true, (141317/500000)⟩, ⟨57, true, (7059/50000)⟩, ⟨456, true, (65369/500000)⟩, ⟨358, true, (172487/1000000)⟩, ⟨389, true, (49317/250000)⟩, ⟨138, true, (99603/500000)⟩, ⟨359, false, (463597/1000000)⟩, ⟨237, true, (20369/62500)⟩, ⟨24, true, (37847/200000)⟩, ⟨478, true, (36463/100000)⟩, ⟨458, true, (315727/1000000)⟩, ⟨139, true, (78717/250000)⟩, ⟨349, true, (597591/1000000)⟩, ⟨347, true, (101327/250000)⟩, ⟨134, true, (721029/1000000)⟩, ⟨345, true, (197993/500000)⟩, ⟨258, true, (688511/1000000)⟩, ⟨256, true, (448373/1000000)⟩, ⟨248, true, (66411/125000)⟩, ⟨245, true, (494503/1000000)⟩, ⟨235, true, (646857/1000000)⟩, ⟨16, true, (397399/1000000)⟩, ⟨58, true, (137573/200000)⟩, ⟨56, true, (28563/62500)⟩, ⟨48, true, (566361/1000000)⟩, ⟨35, true, (165127/250000)⟩, ⟨456, false, (176119/1000000)⟩, ⟨369, true, (160563/500000)⟩, ⟨367, true, (54827/250000)⟩, ⟨136, true, (211393/500000)⟩, ⟨579, true, (71459/500000)⟩, ⟨27, true, (663/6250)⟩, ⟨356, false, (27401/125000)⟩, ⟨256, false, (136171/250000)⟩, ⟨26, true, (5887/40000)⟩, ⟨17, true, (180273/1000000)⟩, ⟨578, true, (265841/1000000)⟩, ⟨567, true, (96571/500000)⟩, ⟨457, true, (227009/1000000)⟩, ⟨569, true, (37587/250000)⟩, ⟨67, true, (62063/500000)⟩, ⟨135, false, (604987/1000000)⟩, ⟨145, false, (141159/500000)⟩, ⟨134, false, (818991/1000000)⟩, ⟨123, true, (535639/1000000)⟩, ⟨357, true, (228723/1000000)⟩, ⟨245, false, (19669/31250)⟩, ⟨234, true, (535639/1000000)⟩, ⟨34, true, (146517/250000)⟩, ⟨247, true, (87247/500000)⟩, ⟨146, true, (205243/1000000)⟩, ⟨37, true, (58409/200000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 41, 42, 43, 47, 51, 53, 54, 55, 56, 57, 61, 62, 64, 68, 69, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 10, [15, 70, 76, 72, 42], ⟨359, true, (62709/200000)⟩⟩, ⟨.polynomial 10, [16, 71, 77, 73, 7], ⟨145, true, (9547/50000)⟩⟩, ⟨.polynomial 121, [5, 74, 1, 12, 59], ⟨589, true, (129539/500000)⟩⟩, ⟨.polynomial 81, [88, 14, 86, 47, 69], ⟨129, true, (60743/500000)⟩⟩, ⟨.polynomial 133, [82, 73, 78, 6, 36], ⟨468, true, (94921/1000000)⟩⟩, ⟨.polynomial 126, [75, 56, 16, 6, 4, 40, 46], ⟨79, true, (211801/1000000)⟩⟩, ⟨.polynomial 82, [75, 53, 80, 25, 9, 87, 65], ⟨356, true, (176599/1000000)⟩⟩, ⟨.polynomial 20, [55, 86, 20, 93, 91, 27, 53], ⟨37, true, (37107/125000)⟩⟩]
def state82 : List Endpoint := [⟨37, true, (37107/125000)⟩, ⟨356, true, (176599/1000000)⟩, ⟨79, true, (211801/1000000)⟩, ⟨468, true, (94921/1000000)⟩, ⟨129, true, (60743/500000)⟩, ⟨589, true, (129539/500000)⟩, ⟨145, true, (9547/50000)⟩, ⟨359, true, (62709/200000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 84, [92, 24, 17, 94, 32, 87, 54], ⟨78, true, (288589/1000000)⟩⟩, ⟨.polynomial 85, [30, 88, 77, 95, 49, 89, 42], ⟨17, true, (45273/250000)⟩⟩, ⟨.polynomial 86, [23, 10, 83, 29, 22, 89, 71], ⟨479, true, (28927/100000)⟩⟩, ⟨.polynomial 87, [61, 90, 79, 30, 82, 91, 44], ⟨147, true, (181537/1000000)⟩⟩, ⟨.polynomial 102, [35, 89, 81, 60, 34, 90, 69], ⟨68, true, (181273/500000)⟩⟩, ⟨.polynomial 113, [62, 18, 22, 57, 31, 88, 56], ⟨278, true, (341249/1000000)⟩⟩, ⟨.polynomial 134, [31, 25, 53, 58, 14, 43, 55], ⟨269, true, (281993/500000)⟩⟩, ⟨.polynomial 104, [94, 26, 45, 59, 15, 90, 56], ⟨279, true, (43677/200000)⟩⟩]
def state83 : List Endpoint := [⟨279, true, (43677/200000)⟩, ⟨269, true, (281993/500000)⟩, ⟨278, true, (341249/1000000)⟩, ⟨68, true, (181273/500000)⟩, ⟨147, true, (181537/1000000)⟩, ⟨479, true, (28927/100000)⟩, ⟨17, true, (45273/250000)⟩, ⟨78, true, (288589/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 28, [103, 18, 41, 97, 102, 94, 77], ⟨46, true, (120661/1000000)⟩⟩, ⟨.polynomial 106, [93, 98, 97, 95, 61, 19, 78], ⟨146, true, (208167/1000000)⟩⟩, ⟨.polynomial 91, [88, 96, 29, 20, 17, 0, 59], ⟨469, true, (7609/40000)⟩⟩, ⟨.polynomial 92, [106, 57, 39, 103, 105, 32, 86], ⟨247, true, (176653/1000000)⟩⟩, ⟨.polynomial 107, [68, 89, 98, 42, 3, 23, 76], ⟨36, true, (6009/15625)⟩⟩, ⟨.polynomial 94, [68, 90, 99, 37, 102, 24, 77], ⟨236, true, (358619/1000000)⟩⟩, ⟨.polynomial 127, [92, 50, 33, 59, 21, 90, 63], ⟨679, true, (5701/31250)⟩⟩, ⟨.polynomial 114, [70, 92, 42, 97, 43, 18, 80], ⟨268, true, (354047/1000000)⟩⟩]
def state84 : List Endpoint := [⟨268, true, (354047/1000000)⟩, ⟨679, true, (5701/31250)⟩, ⟨236, true, (358619/1000000)⟩, ⟨36, true, (6009/15625)⟩, ⟨247, true, (176653/1000000)⟩, ⟨469, true, (7609/40000)⟩, ⟨146, true, (208167/1000000)⟩, ⟨46, true, (120661/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 33, [22, 98, 100, 19, 38, 93, 81], ⟨168, true, (309837/1000000)⟩⟩, ⟨.polynomial 34, [63, 99, 70, 20, 38, 94, 82], ⟨678, true, (90667/500000)⟩⟩, ⟨.polynomial 135, [80, 111, 70], ⟨13, true, (379639/1000000)⟩⟩, ⟨.polynomial 36, [6, 10, 105], ⟨34, true, (598237/1000000)⟩⟩, ⟨.polynomial 39, [11, 15, 23], ⟨48, true, (36133/62500)⟩⟩, ⟨.polynomial 123, [30, 69, 66], ⟨56, true, (28653/62500)⟩⟩, ⟨.polynomial 128, [20, 70, 98], ⟨16, true, (199109/500000)⟩⟩, ⟨.polynomial 40, [9, 112, 109], ⟨234, true, (544619/1000000)⟩⟩]
def state85 : List Endpoint := [⟨234, true, (544619/1000000)⟩, ⟨16, true, (199109/500000)⟩, ⟨56, true, (28653/62500)⟩, ⟨48, true, (36133/62500)⟩, ⟨34, true, (598237/1000000)⟩, ⟨13, true, (379639/1000000)⟩, ⟨678, true, (90667/500000)⟩, ⟨168, true, (309837/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨234, true, (544619/1000000)⟩, ⟨16, true, (199109/500000)⟩, ⟨56, true, (28653/62500)⟩, ⟨48, true, (36133/62500)⟩, ⟨34, true, (598237/1000000)⟩, ⟨13, true, (379639/1000000)⟩, ⟨678, true, (90667/500000)⟩, ⟨168, true, (309837/1000000)⟩, ⟨268, true, (354047/1000000)⟩, ⟨679, true, (5701/31250)⟩, ⟨236, true, (358619/1000000)⟩, ⟨247, true, (176653/1000000)⟩, ⟨469, true, (7609/40000)⟩, ⟨146, true, (208167/1000000)⟩, ⟨279, true, (43677/200000)⟩, ⟨269, true, (281993/500000)⟩, ⟨278, true, (341249/1000000)⟩, ⟨147, true, (181537/1000000)⟩, ⟨479, true, (28927/100000)⟩, ⟨78, true, (288589/1000000)⟩, ⟨37, true, (37107/125000)⟩, ⟨356, true, (176599/1000000)⟩, ⟨79, true, (211801/1000000)⟩, ⟨468, true, (94921/1000000)⟩, ⟨129, true, (60743/500000)⟩, ⟨589, true, (129539/500000)⟩, ⟨145, true, (9547/50000)⟩, ⟨359, true, (62709/200000)⟩, ⟨259, true, (141317/500000)⟩, ⟨456, true, (65369/500000)⟩, ⟨358, true, (172487/1000000)⟩, ⟨389, true, (49317/250000)⟩, ⟨138, true, (99603/500000)⟩, ⟨237, true, (20369/62500)⟩, ⟨24, true, (37847/200000)⟩, ⟨139, true, (78717/250000)⟩, ⟨347, true, (101327/250000)⟩, ⟨256, true, (448373/1000000)⟩, ⟨456, false, (176119/1000000)⟩, ⟨369, true, (160563/500000)⟩, ⟨367, true, (54827/250000)⟩, ⟨136, true, (211393/500000)⟩, ⟨27, true, (663/6250)⟩, ⟨256, false, (136171/250000)⟩, ⟨26, true, (5887/40000)⟩, ⟨578, true, (265841/1000000)⟩, ⟨457, true, (227009/1000000)⟩, ⟨269, false, (728113/1000000)⟩, ⟨126, false, (709071/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40, 43, 45, 49, 58, 59, 60, 61, 63, 65, 66, 68, 70, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 115, [75, 43, 38], ⟨245, false, (627803/1000000)⟩⟩, ⟨.polynomial 96, [12, 74, 47], ⟨245, true, (248331/500000)⟩⟩, ⟨.polynomial 41, [77, 10, 25], ⟨248, true, (33873/62500)⟩⟩, ⟨.polynomial 116, [76, 19, 48], ⟨258, true, (70009/100000)⟩⟩, ⟨.polynomial 44, [76, 25, 33], ⟨345, true, (400337/1000000)⟩⟩, ⟨.polynomial 124, [77, 46, 18], ⟨134, true, (723953/1000000)⟩⟩, ⟨.polynomial 46, [78, 45, 18], ⟨349, true, (604351/1000000)⟩⟩, ⟨.polynomial 130, [57, 30, 70], ⟨456, false, (87133/500000)⟩⟩]
def state86 : List Endpoint := [⟨456, false, (87133/500000)⟩, ⟨349, true, (604351/1000000)⟩, ⟨134, true, (723953/1000000)⟩, ⟨345, true, (400337/1000000)⟩, ⟨258, true, (70009/100000)⟩, ⟨248, true, (33873/62500)⟩, ⟨245, true, (248331/500000)⟩, ⟨245, false, (627803/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 49, [73, 31, 14], ⟨478, true, (73851/200000)⟩⟩, ⟨.polynomial 55, [45, 60], ⟨357, true, (229389/1000000)⟩⟩, ⟨.polynomial 57, [10], ⟨123, true, (544619/1000000)⟩⟩, ⟨.polynomial 58, [37], ⟨134, false, (40453/50000)⟩⟩, ⟨.polynomial 58, [6], ⟨145, false, (276047/1000000)⟩⟩, ⟨.polynomial 59, [8], ⟨135, false, (599663/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [72, 32, 36, 92, 58, 89, 29], ⟨267, true, (82679/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 87, 90, 25, 57, 35, 93], ⟨67, true, (124849/1000000)⟩⟩]
def state87 : List Endpoint := [⟨67, true, (124849/1000000)⟩, ⟨267, true, (82679/500000)⟩, ⟨135, false, (599663/1000000)⟩, ⟨145, false, (276047/1000000)⟩, ⟨134, false, (40453/50000)⟩, ⟨123, true, (544619/1000000)⟩, ⟨357, true, (229389/1000000)⟩, ⟨478, true, (73851/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [72, 88, 91, 26, 5, 4], ⟨136, false, (245767/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [73, 89, 92, 27, 15, 12], ⟨456, true, (65847/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [74, 90, 93, 28, 46, 45, 84], ⟨569, true, (153221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [74, 9, 92, 52, 8, 93], ⟨127, true, (226351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [75, 10, 93, 53, 94, 90], ⟨157, true, (180791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [76, 11, 94, 54, 45, 56, 85], ⟨179, true, (32341/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [76, 89, 36, 55, 20, 17, 88], ⟨457, true, (233083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [77, 90, 37, 56, 60, 44, 4], ⟨567, true, (98397/500000)⟩⟩]
def state88 : List Endpoint := [⟨567, true, (98397/500000)⟩, ⟨457, true, (233083/1000000)⟩, ⟨179, true, (32341/250000)⟩, ⟨157, true, (180791/1000000)⟩, ⟨127, true, (226351/1000000)⟩, ⟨569, true, (153221/1000000)⟩, ⟨456, true, (65847/500000)⟩, ⟨136, false, (245767/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [78, 91, 38, 57, 20, 54, 49], ⟨578, true, (137967/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,5, true⟩, [68, 1, 10, 98, 105, 27], ⟨57, true, (142619/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,8, false⟩, [74, 88, 11, 6, 102, 58, 94], ⟨378, true, (117767/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [74, 36, 41, 12, 106, 28, 104], ⟨17, true, (5767/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [79, 10, 49, 100, 109, 62, 108], ⟨26, true, (149097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [80, 11, 50, 101, 84, 28], ⟨256, false, (271589/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [18, 43, 71, 102, 84, 82, 54], ⟨269, false, (145573/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [19, 48, 100, 67, 31, 20], ⟨237, true, (83859/250000)⟩⟩]
def state89 : List Endpoint := [⟨237, true, (83859/250000)⟩, ⟨269, false, (145573/200000)⟩, ⟨256, false, (271589/500000)⟩, ⟨26, true, (149097/1000000)⟩, ⟨17, true, (5767/31250)⟩, ⟨378, true, (117767/1000000)⟩, ⟨57, true, (142619/1000000)⟩, ⟨578, true, (137967/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨237, true, (83859/250000)⟩, ⟨269, false, (145573/200000)⟩, ⟨256, false, (271589/500000)⟩, ⟨26, true, (149097/1000000)⟩, ⟨17, true, (5767/31250)⟩, ⟨378, true, (117767/1000000)⟩, ⟨57, true, (142619/1000000)⟩, ⟨578, true, (137967/500000)⟩, ⟨567, true, (98397/500000)⟩, ⟨457, true, (233083/1000000)⟩, ⟨179, true, (32341/250000)⟩, ⟨157, true, (180791/1000000)⟩, ⟨569, true, (153221/1000000)⟩, ⟨456, true, (65847/500000)⟩, ⟨136, false, (245767/500000)⟩, ⟨67, true, (124849/1000000)⟩, ⟨267, true, (82679/500000)⟩, ⟨135, false, (599663/1000000)⟩, ⟨145, false, (276047/1000000)⟩, ⟨134, false, (40453/50000)⟩, ⟨123, true, (544619/1000000)⟩, ⟨357, true, (229389/1000000)⟩, ⟨478, true, (73851/200000)⟩, ⟨456, false, (87133/500000)⟩, ⟨349, true, (604351/1000000)⟩, ⟨134, true, (723953/1000000)⟩, ⟨248, true, (33873/62500)⟩, ⟨245, false, (627803/1000000)⟩, ⟨234, true, (544619/1000000)⟩, ⟨48, true, (36133/62500)⟩, ⟨34, true, (598237/1000000)⟩, ⟨13, true, (379639/1000000)⟩, ⟨168, true, (309837/1000000)⟩, ⟨247, true, (176653/1000000)⟩, ⟨469, true, (7609/40000)⟩, ⟨146, true, (208167/1000000)⟩, ⟨279, true, (43677/200000)⟩, ⟨278, true, (341249/1000000)⟩, ⟨78, true, (288589/1000000)⟩, ⟨37, true, (37107/125000)⟩, ⟨356, true, (176599/1000000)⟩, ⟨468, true, (94921/1000000)⟩, ⟨359, true, (62709/200000)⟩, ⟨389, true, (49317/250000)⟩, ⟨138, true, (99603/500000)⟩, ⟨347, true, (101327/250000)⟩, ⟨367, true, (54827/250000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨13, false, (317908317/488281250)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 35, 36, 37, 39, 43, 44, 45, 46, 48, 51, 52, 53, 55, 59, 63, 64, 68, 72, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 11, 67, 21, 79, 78, 77], ⟨27, true, (26549/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 61, 47, 68, 43, 63, 13], ⟨579, true, (146121/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [50, 63, 43, 15, 27, 70, 46], ⟨136, true, (106853/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [51, 64, 44, 16, 48, 24, 8], ⟨367, true, (220853/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [52, 65, 45, 17, 28, 46, 47], ⟨369, true, (332269/1000000)⟩⟩, ⟨.polynomial 97, [44, 11, 26], ⟨35, true, (10451/15625)⟩⟩, ⟨.polynomial 98, [12, 21, 14], ⟨56, true, (232131/500000)⟩⟩, ⟨.polynomial 99, [13, 45, 14], ⟨58, true, (353571/500000)⟩⟩]
def state90 : List Endpoint := [⟨58, true, (353571/500000)⟩, ⟨56, true, (232131/500000)⟩, ⟨35, true, (10451/15625)⟩, ⟨369, true, (332269/1000000)⟩, ⟨367, true, (220853/1000000)⟩, ⟨136, true, (106853/250000)⟩, ⟨579, true, (146121/1000000)⟩, ⟨27, true, (26549/250000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 64, [12, 23, 68], ⟨16, true, (402393/1000000)⟩⟩, ⟨.polynomial 65, [9, 80, 30], ⟨235, true, (26313/40000)⟩⟩, ⟨.polynomial 66, [10, 46, 75], ⟨239, true, (646821/1000000)⟩⟩, ⟨.polynomial 67, [44, 82, 20], ⟨245, true, (31421/62500)⟩⟩, ⟨.polynomial 68, [83, 28, 20], ⟨256, true, (28447/62500)⟩⟩, ⟨.polynomial 69, [84, 50, 20], ⟨258, true, (710183/1000000)⟩⟩, ⟨.polynomial 100, [84, 54, 27], ⟨345, true, (401293/1000000)⟩⟩, ⟨.polynomial 117, [85, 12, 50], ⟨134, true, (728579/1000000)⟩⟩]
def state91 : List Endpoint := [⟨134, true, (728579/1000000)⟩, ⟨345, true, (401293/1000000)⟩, ⟨258, true, (710183/1000000)⟩, ⟨256, true, (28447/62500)⟩, ⟨245, true, (31421/62500)⟩, ⟨239, true, (646821/1000000)⟩, ⟨235, true, (26313/40000)⟩, ⟨16, true, (402393/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 70, [86, 12, 79], ⟨347, true, (406853/1000000)⟩⟩, ⟨.polynomial 71, [87, 12, 51], ⟨349, true, (307747/500000)⟩⟩, ⟨.polynomial 72, [85, 83, 28], ⟨139, true, (78841/250000)⟩⟩, ⟨.polynomial 1, [32, 60, 80], ⟨458, true, (63923/200000)⟩⟩, ⟨.polynomial 136, [99, 6, 98, 94, 73], ⟨28, true, (110571/1000000)⟩⟩, ⟨.polynomial 75, [49, 88, 41, 4, 40], ⟨237, true, (84119/250000)⟩⟩, ⟨.polynomial 125, [74, 39, 42, 64, 12], ⟨139, false, (13171/31250)⟩⟩, ⟨.polynomial 125, [75, 40, 13, 4, 43], ⟨359, false, (441709/1000000)⟩⟩]
def state92 : List Endpoint := [⟨359, false, (441709/1000000)⟩, ⟨139, false, (13171/31250)⟩, ⟨237, true, (84119/250000)⟩, ⟨28, true, (110571/1000000)⟩, ⟨458, true, (63923/200000)⟩, ⟨139, true, (78841/250000)⟩, ⟨349, true, (307747/500000)⟩, ⟨347, true, (406853/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 76, [44, 90, 98, 21, 71], ⟨138, true, (101017/500000)⟩⟩, ⟨.polynomial 77, [99, 20, 14, 91, 72], ⟨389, true, (203501/1000000)⟩⟩, ⟨.polynomial 78, [94, 92, 66, 1, 40], ⟨358, true, (177753/1000000)⟩⟩, ⟨.polynomial 120, [15, 97, 100, 12, 81], ⟨456, true, (66363/500000)⟩⟩, ⟨.polynomial 112, [106, 36, 21, 99, 30], ⟨57, true, (14401/100000)⟩⟩, ⟨.polynomial 137, [19, 91, 101, 71, 46], ⟨259, true, (146037/500000)⟩⟩, ⟨.polynomial 10, [15, 92, 98, 94, 48], ⟨359, true, (40307/125000)⟩⟩, ⟨.polynomial 10, [16, 93, 99, 95, 7], ⟨145, true, (201519/1000000)⟩⟩]
def state93 : List Endpoint := [⟨145, true, (201519/1000000)⟩, ⟨359, true, (40307/125000)⟩, ⟨259, true, (146037/500000)⟩, ⟨57, true, (14401/100000)⟩, ⟨456, true, (66363/500000)⟩, ⟨358, true, (177753/1000000)⟩, ⟨389, true, (203501/1000000)⟩, ⟨138, true, (101017/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 121, [5, 96, 1, 12, 81], ⟨589, true, (269341/1000000)⟩⟩, ⟨.polynomial 81, [110, 14, 108, 53, 91], ⟨129, true, (3071/25000)⟩⟩, ⟨.polynomial 138, [65, 96, 109, 102, 11], ⟨15, true, (206417/1000000)⟩⟩, ⟨.polynomial 139, [105, 67, 101, 70, 49], ⟨468, true, (12251/125000)⟩⟩, ⟨.polynomial 126, [98, 75, 17, 7, 5, 40, 53], ⟨79, true, (13813/62500)⟩⟩, ⟨.polynomial 82, [98, 65, 103, 25, 10, 110, 88], ⟨356, true, (1799/10000)⟩⟩, ⟨.polynomial 20, [68, 109, 21, 116, 114, 28, 65], ⟨37, true, (7537/25000)⟩⟩, ⟨.polynomial 84, [115, 25, 61, 117, 68, 110, 66], ⟨78, true, (36949/125000)⟩⟩]
def state94 : List Endpoint := [⟨78, true, (36949/125000)⟩, ⟨37, true, (7537/25000)⟩, ⟨356, true, (1799/10000)⟩, ⟨79, true, (13813/62500)⟩, ⟨468, true, (12251/125000)⟩, ⟨15, true, (206417/1000000)⟩, ⟨129, true, (3071/25000)⟩, ⟨589, true, (269341/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨78, true, (36949/125000)⟩, ⟨37, true, (7537/25000)⟩, ⟨356, true, (1799/10000)⟩, ⟨79, true, (13813/62500)⟩, ⟨468, true, (12251/125000)⟩, ⟨15, true, (206417/1000000)⟩, ⟨129, true, (3071/25000)⟩, ⟨589, true, (269341/1000000)⟩, ⟨145, true, (201519/1000000)⟩, ⟨359, true, (40307/125000)⟩, ⟨259, true, (146037/500000)⟩, ⟨57, true, (14401/100000)⟩, ⟨456, true, (66363/500000)⟩, ⟨358, true, (177753/1000000)⟩, ⟨389, true, (203501/1000000)⟩, ⟨138, true, (101017/500000)⟩, ⟨237, true, (84119/250000)⟩, ⟨28, true, (110571/1000000)⟩, ⟨458, true, (63923/200000)⟩, ⟨139, true, (78841/250000)⟩, ⟨349, true, (307747/500000)⟩, ⟨347, true, (406853/1000000)⟩, ⟨134, true, (728579/1000000)⟩, ⟨256, true, (28447/62500)⟩, ⟨245, true, (31421/62500)⟩, ⟨235, true, (26313/40000)⟩, ⟨16, true, (402393/1000000)⟩, ⟨58, true, (353571/500000)⟩, ⟨35, true, (10451/15625)⟩, ⟨369, true, (332269/1000000)⟩, ⟨136, true, (106853/250000)⟩, ⟨579, true, (146121/1000000)⟩, ⟨27, true, (26549/250000)⟩, ⟨269, false, (145573/200000)⟩, ⟨256, false, (271589/500000)⟩, ⟨26, true, (149097/1000000)⟩, ⟨578, true, (137967/500000)⟩, ⟨567, true, (98397/500000)⟩, ⟨457, true, (233083/1000000)⟩, ⟨569, true, (153221/1000000)⟩, ⟨67, true, (124849/1000000)⟩, ⟨135, false, (599663/1000000)⟩, ⟨134, false, (40453/50000)⟩, ⟨123, true, (544619/1000000)⟩, ⟨357, true, (229389/1000000)⟩, ⟨478, true, (73851/200000)⟩, ⟨456, false, (87133/500000)⟩, ⟨248, true, (33873/62500)⟩, ⟨234, true, (544619/1000000)⟩, ⟨34, true, (598237/1000000)⟩, ⟨247, true, (176653/1000000)⟩, ⟨146, true, (208167/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32, 34, 35, 37, 38, 39, 41, 42, 43, 47, 48, 49, 52, 55, 57, 59, 60, 61, 62, 63, 66, 68, 70, 73, 75, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 86, [21, 10, 69, 24, 20, 75, 58], ⟨479, true, (298249/1000000)⟩⟩, ⟨.polynomial 87, [52, 76, 65, 25, 68, 77, 35], ⟨147, true, (3679/20000)⟩⟩, ⟨.polynomial 122, [26, 17, 20, 45, 49, 74, 44], ⟨258, true, (71303/100000)⟩⟩, ⟨.polynomial 140, [80, 74, 70, 46, 53, 33, 45], ⟨267, true, (33323/200000)⟩⟩, ⟨.polynomial 113, [54, 19, 49, 47, 51, 75, 46], ⟨278, true, (14199/40000)⟩⟩, ⟨.polynomial 134, [28, 24, 44, 48, 15, 35, 46], ⟨269, true, (293349/500000)⟩⟩, ⟨.polynomial 104, [81, 25, 37, 49, 16, 77, 47], ⟨279, true, (113457/500000)⟩⟩, ⟨.polynomial 28, [90, 19, 35, 84, 89, 81, 65], ⟨46, true, (121949/1000000)⟩⟩]
def state95 : List Endpoint := [⟨46, true, (121949/1000000)⟩, ⟨279, true, (113457/500000)⟩, ⟨269, true, (293349/500000)⟩, ⟨278, true, (14199/40000)⟩, ⟨267, true, (33323/200000)⟩, ⟨258, true, (71303/100000)⟩, ⟨147, true, (3679/20000)⟩, ⟨479, true, (298249/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 106, [80, 85, 84, 82, 51, 20, 66], ⟨146, true, (52797/250000)⟩⟩, ⟨.polynomial 91, [75, 83, 28, 21, 18, 0, 50], ⟨469, true, (39557/200000)⟩⟩, ⟨.polynomial 141, [92, 55, 7, 90, 27, 48, 70], ⟨247, true, (45071/250000)⟩⟩, ⟨.polynomial 107, [60, 76, 85, 38, 3, 24, 64], ⟨36, true, (395037/1000000)⟩⟩, ⟨.polynomial 94, [60, 77, 86, 9, 89, 25, 65], ⟨236, true, (368573/1000000)⟩⟩, ⟨.polynomial 29, [87, 49, 80, 26, 34, 78, 66], ⟨367, true, (55241/250000)⟩⟩, ⟨.polynomial 127, [80, 0, 33, 51, 23, 78, 55], ⟨679, true, (187771/1000000)⟩⟩, ⟨.polynomial 114, [63, 80, 39, 85, 40, 19, 69], ⟨268, true, (36457/100000)⟩⟩]
def state96 : List Endpoint := [⟨268, true, (36457/100000)⟩, ⟨679, true, (187771/1000000)⟩, ⟨367, true, (55241/250000)⟩, ⟨236, true, (368573/1000000)⟩, ⟨36, true, (395037/1000000)⟩, ⟨247, true, (45071/250000)⟩, ⟨469, true, (39557/200000)⟩, ⟨146, true, (52797/250000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 33, [24, 86, 88, 20, 38, 81, 70], ⟨168, true, (317499/1000000)⟩⟩, ⟨.polynomial 34, [55, 87, 61, 21, 38, 82, 71], ⟨678, true, (184667/1000000)⟩⟩, ⟨.polynomial 36, [6, 10, 92], ⟨34, true, (304993/500000)⟩⟩, ⟨.polynomial 123, [30, 59, 56], ⟨56, true, (465653/1000000)⟩⟩, ⟨.polynomial 40, [7, 97, 94], ⟨234, true, (554573/1000000)⟩⟩, ⟨.polynomial 115, [98, 55, 67], ⟨245, false, (156111/250000)⟩⟩, ⟨.polynomial 96, [11, 97, 60], ⟨245, true, (506367/1000000)⟩⟩, ⟨.polynomial 41, [100, 7, 27], ⟨248, true, (277789/500000)⟩⟩]
def state97 : List Endpoint := [⟨248, true, (277789/500000)⟩, ⟨245, true, (506367/1000000)⟩, ⟨245, false, (156111/250000)⟩, ⟨234, true, (554573/1000000)⟩, ⟨56, true, (465653/1000000)⟩, ⟨34, true, (304993/500000)⟩, ⟨678, true, (184667/1000000)⟩, ⟨168, true, (317499/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 43, [99, 20, 61], ⟨256, true, (456409/1000000)⟩⟩, ⟨.polynomial 116, [100, 20, 61], ⟨258, true, (723909/1000000)⟩⟩, ⟨.polynomial 44, [100, 28, 38], ⟨345, true, (202813/500000)⟩⟩, ⟨.polynomial 124, [101, 57, 18], ⟨134, true, (1829/2500)⟩⟩, ⟨.polynomial 45, [102, 14, 95], ⟨347, true, (101741/250000)⟩⟩, ⟨.polynomial 46, [103, 58, 19], ⟨349, true, (311527/500000)⟩⟩, ⟨.polynomial 49, [97, 34, 12], ⟨478, true, (15027/40000)⟩⟩, ⟨.polynomial 55, [2, 85], ⟨357, true, (230327/1000000)⟩⟩]
def state98 : List Endpoint := [⟨357, true, (230327/1000000)⟩, ⟨478, true, (15027/40000)⟩, ⟨349, true, (311527/500000)⟩, ⟨347, true, (101741/250000)⟩, ⟨134, true, (1829/2500)⟩, ⟨345, true, (202813/500000)⟩, ⟨258, true, (723909/1000000)⟩, ⟨256, true, (456409/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨357, true, (230327/1000000)⟩, ⟨478, true, (15027/40000)⟩, ⟨349, true, (311527/500000)⟩, ⟨347, true, (101741/250000)⟩, ⟨134, true, (1829/2500)⟩, ⟨345, true, (202813/500000)⟩, ⟨258, true, (723909/1000000)⟩, ⟨256, true, (456409/1000000)⟩, ⟨248, true, (277789/500000)⟩, ⟨245, true, (506367/1000000)⟩, ⟨245, false, (156111/250000)⟩, ⟨234, true, (554573/1000000)⟩, ⟨56, true, (465653/1000000)⟩, ⟨34, true, (304993/500000)⟩, ⟨168, true, (317499/1000000)⟩, ⟨679, true, (187771/1000000)⟩, ⟨236, true, (368573/1000000)⟩, ⟨36, true, (395037/1000000)⟩, ⟨247, true, (45071/250000)⟩, ⟨469, true, (39557/200000)⟩, ⟨146, true, (52797/250000)⟩, ⟨279, true, (113457/500000)⟩, ⟨269, true, (293349/500000)⟩, ⟨278, true, (14199/40000)⟩, ⟨147, true, (3679/20000)⟩, ⟨479, true, (298249/1000000)⟩, ⟨78, true, (36949/125000)⟩, ⟨37, true, (7537/25000)⟩, ⟨356, true, (1799/10000)⟩, ⟨79, true, (13813/62500)⟩, ⟨468, true, (12251/125000)⟩, ⟨15, true, (206417/1000000)⟩, ⟨129, true, (3071/25000)⟩, ⟨589, true, (269341/1000000)⟩, ⟨145, true, (201519/1000000)⟩, ⟨359, true, (40307/125000)⟩, ⟨259, true, (146037/500000)⟩, ⟨358, true, (177753/1000000)⟩, ⟨389, true, (203501/1000000)⟩, ⟨138, true, (101017/500000)⟩, ⟨237, true, (84119/250000)⟩, ⟨139, true, (78841/250000)⟩, ⟨16, true, (402393/1000000)⟩, ⟨136, true, (106853/250000)⟩, ⟨27, true, (26549/250000)⟩, ⟨269, false, (145573/200000)⟩, ⟨256, false, (271589/500000)⟩, ⟨26, true, (149097/1000000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨49, false, (821924989909/1000000000000)⟩, ⟨48, false, (144677/200000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 51, 58, 62, 64, 65, 66, 67, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 57, [11], ⟨123, true, (554573/1000000)⟩⟩, ⟨.polynomial 58, [35], ⟨134, false, (798481/1000000)⟩⟩, ⟨.polynomial 58, [6], ⟨145, false, (671/2500)⟩⟩, ⟨.polynomial 59, [8], ⟨135, false, (297187/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [61, 29, 33, 80, 51, 77, 26], ⟨267, true, (169217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [60, 75, 78, 21, 49, 32, 81], ⟨67, true, (25109/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [61, 76, 79, 22, 5, 4], ⟨136, false, (2413/5000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [62, 77, 80, 23, 16, 12], ⟨456, true, (26779/200000)⟩⟩]
def state99 : List Endpoint := [⟨456, true, (26779/200000)⟩, ⟨136, false, (2413/5000)⟩, ⟨67, true, (25109/200000)⟩, ⟨267, true, (169217/1000000)⟩, ⟨135, false, (297187/500000)⟩, ⟨145, false, (671/2500)⟩, ⟨134, false, (798481/1000000)⟩, ⟨123, true, (554573/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [63, 78, 81, 24, 44, 43, 72], ⟨569, true, (31183/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [63, 9, 80, 49, 41, 50, 71], ⟨179, true, (64939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [63, 75, 31, 50, 19, 15, 74], ⟨457, true, (119703/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,6, true⟩, [64, 76, 32, 51, 18, 39, 2], ⟨567, true, (50151/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [65, 77, 33, 52, 18, 49, 45], ⟨578, true, (143493/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,5, true⟩, [59, 1, 8, 84, 91, 25], ⟨57, true, (72749/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [60, 2, 9, 85, 24, 87], ⟨247, false, (270991/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,8, false⟩, [61, 3, 10, 86, 89, 52, 81], ⟨378, true, (119403/1000000)⟩⟩]
def state100 : List Endpoint := [⟨378, true, (119403/1000000)⟩, ⟨247, false, (270991/1000000)⟩, ⟨57, true, (72749/500000)⟩, ⟨578, true, (143493/500000)⟩, ⟨567, true, (50151/250000)⟩, ⟨457, true, (119703/500000)⟩, ⟨179, true, (64939/500000)⟩, ⟨569, true, (31183/200000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [61, 31, 37, 11, 93, 58, 91], ⟨17, true, (94727/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,5, false⟩, [67, 9, 45, 87, 71, 27], ⟨256, false, (54093/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, false⟩, [16, 38, 61, 88, 68, 86], ⟨356, false, (210127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [17, 43, 86, 22, 30, 18], ⟨237, true, (173621/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,1, true⟩, [69, 81, 50, 12, 24, 88, 59], ⟨136, true, (54219/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [70, 82, 51, 13, 24, 21, 5], ⟨367, true, (223257/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [71, 83, 52, 14, 24, 57, 60], ⟨369, true, (17171/50000)⟩⟩, ⟨.polynomial 97, [50, 9, 23], ⟨35, true, (135461/200000)⟩⟩]
def state101 : List Endpoint := [⟨35, true, (135461/200000)⟩, ⟨369, true, (17171/50000)⟩, ⟨367, true, (223257/1000000)⟩, ⟨136, true, (54219/125000)⟩, ⟨237, true, (173621/500000)⟩, ⟨356, false, (210127/1000000)⟩, ⟨256, false, (54093/100000)⟩, ⟨17, true, (94727/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨35, true, (135461/200000)⟩, ⟨369, true, (17171/50000)⟩, ⟨367, true, (223257/1000000)⟩, ⟨136, true, (54219/125000)⟩, ⟨237, true, (173621/500000)⟩, ⟨356, false, (210127/1000000)⟩, ⟨256, false, (54093/100000)⟩, ⟨17, true, (94727/500000)⟩, ⟨247, false, (270991/1000000)⟩, ⟨57, true, (72749/500000)⟩, ⟨578, true, (143493/500000)⟩, ⟨567, true, (50151/250000)⟩, ⟨457, true, (119703/500000)⟩, ⟨179, true, (64939/500000)⟩, ⟨456, true, (26779/200000)⟩, ⟨136, false, (2413/5000)⟩, ⟨67, true, (25109/200000)⟩, ⟨135, false, (297187/500000)⟩, ⟨145, false, (671/2500)⟩, ⟨134, false, (798481/1000000)⟩, ⟨123, true, (554573/1000000)⟩, ⟨357, true, (230327/1000000)⟩, ⟨478, true, (15027/40000)⟩, ⟨248, true, (277789/500000)⟩, ⟨245, false, (156111/250000)⟩, ⟨234, true, (554573/1000000)⟩, ⟨34, true, (304993/500000)⟩, ⟨168, true, (317499/1000000)⟩, ⟨36, true, (395037/1000000)⟩, ⟨247, true, (45071/250000)⟩, ⟨469, true, (39557/200000)⟩, ⟨146, true, (52797/250000)⟩, ⟨278, true, (14199/40000)⟩, ⟨78, true, (36949/125000)⟩, ⟨37, true, (7537/25000)⟩, ⟨356, true, (1799/10000)⟩, ⟨468, true, (12251/125000)⟩, ⟨15, true, (206417/1000000)⟩, ⟨359, true, (40307/125000)⟩, ⟨236, false, (447443/1000000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨248, false, (126664568823/200000000000)⟩, ⟨239, false, (149423/200000)⟩, ⟨235, false, (149423/200000)⟩, ⟨234, false, (126688439973/200000000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨48, false, (144677/200000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (90871030423/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 32, 34, 35, 37, 38, 41, 42, 43, 44, 47, 50, 51, 52, 54, 55, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 63, [65, 9, 12], ⟨45, true, (29869/62500)⟩⟩, ⟨.polynomial 98, [10, 17, 12], ⟨56, true, (471647/1000000)⟩⟩, ⟨.polynomial 99, [11, 35, 12], ⟨58, true, (182019/250000)⟩⟩, ⟨.polynomial 65, [7, 64, 24], ⟨235, true, (670569/1000000)⟩⟩, ⟨.polynomial 67, [33, 65, 16], ⟨245, true, (51269/100000)⟩⟩, ⟨.polynomial 68, [11, 66, 16], ⟨267, false, (123663/500000)⟩⟩, ⟨.polynomial 69, [67, 38, 16], ⟨258, true, (734961/1000000)⟩⟩, ⟨.polynomial 100, [67, 42, 21], ⟨345, true, (81359/200000)⟩⟩]
def state102 : List Endpoint := [⟨345, true, (81359/200000)⟩, ⟨258, true, (734961/1000000)⟩, ⟨267, false, (123663/500000)⟩, ⟨245, true, (51269/100000)⟩, ⟨235, true, (670569/1000000)⟩, ⟨58, true, (182019/250000)⟩, ⟨56, true, (471647/1000000)⟩, ⟨45, true, (29869/62500)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 117, [68, 11, 39], ⟨134, true, (36897/50000)⟩⟩, ⟨.polynomial 70, [69, 11, 62], ⟨347, true, (409257/1000000)⟩⟩, ⟨.polynomial 71, [70, 11, 40], ⟨349, true, (126841/200000)⟩⟩, ⟨.polynomial 72, [68, 66, 24], ⟨139, true, (157939/500000)⟩⟩, ⟨.polynomial 1, [26, 48, 63], ⟨458, true, (324903/1000000)⟩⟩, ⟨.polynomial 136, [81, 6, 80, 77, 58], ⟨28, true, (22731/200000)⟩⟩, ⟨.polynomial 142, [34, 75, 18, 76, 59], ⟨127, true, (237971/1000000)⟩⟩, ⟨.polynomial 75, [40, 72, 35, 5, 34], ⟨237, true, (69767/200000)⟩⟩]
def state103 : List Endpoint := [⟨237, true, (69767/200000)⟩, ⟨127, true, (237971/1000000)⟩, ⟨28, true, (22731/200000)⟩, ⟨458, true, (324903/1000000)⟩, ⟨139, true, (157939/500000)⟩, ⟨349, true, (126841/200000)⟩, ⟨347, true, (409257/1000000)⟩, ⟨134, true, (36897/50000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 125, [60, 33, 12, 4, 36], ⟨359, false, (418787/1000000)⟩⟩, ⟨.polynomial 143, [13, 72, 1, 55, 61], ⟨357, true, (234029/1000000)⟩⟩, ⟨.polynomial 76, [38, 74, 82, 21, 57], ⟨138, true, (205421/1000000)⟩⟩, ⟨.polynomial 78, [77, 75, 54, 0, 34], ⟨358, true, (22961/125000)⟩⟩, ⟨.polynomial 5, [68, 28, 85, 43, 42], ⟨24, false, (192137/500000)⟩⟩, ⟨.polynomial 120, [16, 81, 84, 13, 67], ⟨456, true, (26999/200000)⟩⟩, ⟨.polynomial 112, [89, 33, 20, 83, 28], ⟨57, true, (147133/1000000)⟩⟩, ⟨.polynomial 80, [22, 75, 60, 77, 41], ⟨59, true, (47423/200000)⟩⟩]
def state104 : List Endpoint := [⟨59, true, (47423/200000)⟩, ⟨57, true, (147133/1000000)⟩, ⟨456, true, (26999/200000)⟩, ⟨24, false, (192137/500000)⟩, ⟨358, true, (22961/125000)⟩, ⟨138, true, (205421/1000000)⟩, ⟨357, true, (234029/1000000)⟩, ⟨359, false, (418787/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 8, [19, 76, 86, 78, 42], ⟨259, true, (37949/125000)⟩⟩, ⟨.polynomial 10, [17, 77, 83, 79, 43], ⟨359, true, (6671/20000)⟩⟩, ⟨.polynomial 10, [18, 78, 84, 80, 9], ⟨145, true, (213771/1000000)⟩⟩, ⟨.polynomial 13, [18, 79, 15, 0, 44], ⟨149, true, (229071/1000000)⟩⟩, ⟨.polynomial 144, [56, 79, 26, 84, 33], ⟨68, true, (76717/200000)⟩⟩, ⟨.polynomial 139, [89, 56, 85, 60, 44], ⟨468, true, (101881/1000000)⟩⟩, ⟨.polynomial 126, [82, 64, 18, 7, 4, 37, 47], ⟨79, true, (115841/500000)⟩⟩, ⟨.polynomial 145, [82, 65, 87, 8, 11, 47, 36], ⟨78, true, (308299/1000000)⟩⟩]
def state105 : List Endpoint := [⟨78, true, (308299/1000000)⟩, ⟨79, true, (115841/500000)⟩, ⟨468, true, (101881/1000000)⟩, ⟨68, true, (76717/200000)⟩, ⟨149, true, (229071/1000000)⟩, ⟨145, true, (213771/1000000)⟩, ⟨359, true, (6671/20000)⟩, ⟨259, true, (37949/125000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 82, [83, 57, 88, 27, 12, 95, 75], ⟨356, true, (36739/200000)⟩⟩, ⟨.polynomial 20, [59, 94, 23, 100, 98, 29, 57], ⟨37, true, (61487/200000)⟩⟩, ⟨.polynomial 86, [24, 9, 89, 29, 23, 95, 79], ⟨479, true, (154533/500000)⟩⟩, ⟨.polynomial 87, [66, 96, 85, 30, 88, 97, 41], ⟨147, true, (37389/200000)⟩⟩, ⟨.polynomial 146, [88, 20, 24, 97, 10, 21, 53], ⟨279, true, (237549/1000000)⟩⟩, ⟨.polynomial 122, [32, 18, 24, 57, 60, 95, 56], ⟨258, true, (372151/500000)⟩⟩, ⟨.polynomial 147, [33, 26, 92, 58, 13, 29, 55], ⟨249, true, (736161/1000000)⟩⟩, ⟨.polynomial 28, [107, 17, 39, 102, 106, 99, 84], ⟨46, true, (61641/500000)⟩⟩]
def state106 : List Endpoint := [⟨46, true, (61641/500000)⟩, ⟨249, true, (736161/1000000)⟩, ⟨258, true, (372151/500000)⟩, ⟨279, true, (237549/1000000)⟩, ⟨147, true, (37389/200000)⟩, ⟨479, true, (154533/500000)⟩, ⟨37, true, (61487/200000)⟩, ⟨356, true, (36739/200000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨46, true, (61641/500000)⟩, ⟨249, true, (736161/1000000)⟩, ⟨258, true, (372151/500000)⟩, ⟨279, true, (237549/1000000)⟩, ⟨147, true, (37389/200000)⟩, ⟨479, true, (154533/500000)⟩, ⟨37, true, (61487/200000)⟩, ⟨356, true, (36739/200000)⟩, ⟨78, true, (308299/1000000)⟩, ⟨79, true, (115841/500000)⟩, ⟨468, true, (101881/1000000)⟩, ⟨68, true, (76717/200000)⟩, ⟨149, true, (229071/1000000)⟩, ⟨145, true, (213771/1000000)⟩, ⟨359, true, (6671/20000)⟩, ⟨259, true, (37949/125000)⟩, ⟨59, true, (47423/200000)⟩, ⟨57, true, (147133/1000000)⟩, ⟨456, true, (26999/200000)⟩, ⟨24, false, (192137/500000)⟩, ⟨358, true, (22961/125000)⟩, ⟨138, true, (205421/1000000)⟩, ⟨357, true, (234029/1000000)⟩, ⟨237, true, (69767/200000)⟩, ⟨28, true, (22731/200000)⟩, ⟨139, true, (157939/500000)⟩, ⟨349, true, (126841/200000)⟩, ⟨347, true, (409257/1000000)⟩, ⟨134, true, (36897/50000)⟩, ⟨267, false, (123663/500000)⟩, ⟨245, true, (51269/100000)⟩, ⟨235, true, (670569/1000000)⟩, ⟨58, true, (182019/250000)⟩, ⟨17, true, (94727/500000)⟩, ⟨247, false, (270991/1000000)⟩, ⟨578, true, (143493/500000)⟩, ⟨567, true, (50151/250000)⟩, ⟨457, true, (119703/500000)⟩, ⟨179, true, (64939/500000)⟩, ⟨136, false, (2413/5000)⟩, ⟨67, true, (25109/200000)⟩, ⟨135, false, (297187/500000)⟩, ⟨123, true, (554573/1000000)⟩, ⟨478, true, (15027/40000)⟩, ⟨234, true, (554573/1000000)⟩, ⟨34, true, (304993/500000)⟩, ⟨458, false, (362186402843/1000000000000)⟩, ⟨345, false, (17760747793/40000000000)⟩, ⟨249, false, (875499/1000000)⟩, ⟨58, false, (437767/500000)⟩, ⟨35, false, (86865806551/100000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (11116759797/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (22261322887/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 29, 30, 31, 34, 35, 36, 37, 47, 48, 50, 51, 52, 53, 55, 56, 57, 60, 62, 65, 66, 80, 81, 82, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 92, [50, 34, 67, 37, 31, 64, 27], ⟨25, false, (184201/500000)⟩⟩, ⟨.polynomial 141, [67, 44, 3, 65, 25, 38, 50], ⟨247, true, (186553/1000000)⟩⟩, ⟨.polynomial 148, [43, 50, 33, 14, 44, 57, 28], ⟨125, false, (248493/500000)⟩⟩, ⟨.polynomial 107, [48, 55, 63, 35, 3, 23, 49], ⟨36, true, (406103/1000000)⟩⟩, ⟨.polynomial 94, [48, 56, 64, 6, 66, 24, 50], ⟨236, true, (380683/1000000)⟩⟩, ⟨.polynomial 29, [65, 40, 59, 25, 32, 57, 51], ⟨367, true, (225943/1000000)⟩⟩, ⟨.polynomial 149, [73, 57, 48, 46, 71, 0, 35], ⟨13, true, (100359/250000)⟩⟩, ⟨.polynomial 127, [60, 1, 32, 43, 21, 58, 48], ⟨679, true, (24269/125000)⟩⟩]
def state107 : List Endpoint := [⟨679, true, (24269/125000)⟩, ⟨13, true, (100359/250000)⟩, ⟨367, true, (225943/1000000)⟩, ⟨236, true, (380683/1000000)⟩, ⟨36, true, (406103/1000000)⟩, ⟨125, false, (248493/500000)⟩, ⟨247, true, (186553/1000000)⟩, ⟨25, false, (184201/500000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 114, [52, 60, 38, 65, 39, 18, 55], ⟨268, true, (188701/500000)⟩⟩, ⟨.polynomial 33, [22, 66, 67, 19, 37, 61, 56], ⟨168, true, (163437/500000)⟩⟩, ⟨.polynomial 150, [0, 66, 67, 48, 31, 2, 49], ⟨789, true, (8533/50000)⟩⟩, ⟨.polynomial 36, [7, 11, 71], ⟨34, true, (124477/200000)⟩⟩, ⟨.polynomial 108, [18, 29, 34], ⟨35, true, (688597/1000000)⟩⟩, ⟨.polynomial 37, [19, 22, 69], ⟨39, true, (632117/1000000)⟩⟩, ⟨.polynomial 151, [78, 31, 51], ⟨45, true, (479539/1000000)⟩⟩, ⟨.polynomial 38, [79, 48, 19], ⟨14, true, (469399/1000000)⟩⟩]
def state108 : List Endpoint := [⟨14, true, (469399/1000000)⟩, ⟨45, true, (479539/1000000)⟩, ⟨39, true, (632117/1000000)⟩, ⟨35, true, (688597/1000000)⟩, ⟨34, true, (124477/200000)⟩, ⟨789, true, (8533/50000)⟩, ⟨168, true, (163437/500000)⟩, ⟨268, true, (188701/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨14, true, (469399/1000000)⟩, ⟨45, true, (479539/1000000)⟩, ⟨39, true, (632117/1000000)⟩, ⟨35, true, (688597/1000000)⟩, ⟨34, true, (124477/200000)⟩, ⟨789, true, (8533/50000)⟩, ⟨268, true, (188701/500000)⟩, ⟨13, true, (100359/250000)⟩, ⟨236, true, (380683/1000000)⟩, ⟨125, false, (248493/500000)⟩, ⟨247, true, (186553/1000000)⟩, ⟨25, false, (184201/500000)⟩, ⟨46, true, (61641/500000)⟩, ⟨249, true, (736161/1000000)⟩, ⟨279, true, (237549/1000000)⟩, ⟨479, true, (154533/500000)⟩, ⟨356, true, (36739/200000)⟩, ⟨78, true, (308299/1000000)⟩, ⟨79, true, (115841/500000)⟩, ⟨468, true, (101881/1000000)⟩, ⟨68, true, (76717/200000)⟩, ⟨259, true, (37949/125000)⟩, ⟨59, true, (47423/200000)⟩, ⟨57, true, (147133/1000000)⟩, ⟨456, true, (26999/200000)⟩, ⟨24, false, (192137/500000)⟩, ⟨237, true, (69767/200000)⟩, ⟨578, true, (143493/500000)⟩, ⟨457, true, (119703/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 39, 51, 53, 72, 75, 76, 77, 78, 79, 80, 83] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 39, [12, 20, 19], ⟨48, true, (152187/250000)⟩⟩, ⟨.polynomial 152, [36, 19, 16], ⟨49, true, (158437/250000)⟩⟩, ⟨.polynomial 153, [25, 19, 29], ⟨58, true, (371209/500000)⟩⟩, ⟨.polynomial 154, [20, 21, 8], ⟨89, true, (710641/1000000)⟩⟩, ⟨.polynomial 40, [12, 37, 35], ⟨234, true, (566683/1000000)⟩⟩, ⟨.polynomial 155, [31, 19, 34], ⟨239, true, (84923/125000)⟩⟩, ⟨.polynomial 96, [16, 38, 34], ⟨245, true, (518959/1000000)⟩⟩, ⟨.polynomial 41, [40, 13, 26], ⟨248, true, (572283/1000000)⟩⟩]
def state109 : List Endpoint := [⟨248, true, (572283/1000000)⟩, ⟨245, true, (518959/1000000)⟩, ⟨239, true, (84923/125000)⟩, ⟨234, true, (566683/1000000)⟩, ⟨89, true, (710641/1000000)⟩, ⟨58, true, (371209/500000)⟩, ⟨49, true, (158437/250000)⟩, ⟨48, true, (152187/250000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 44, [39, 24, 32], ⟨345, true, (41169/100000)⟩⟩, ⟨.polynomial 57, [4], ⟨123, true, (566683/1000000)⟩⟩]
def state110 : List Endpoint := [⟨123, true, (566683/1000000)⟩, ⟨345, true, (41169/100000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[1, 3]), (1,[0, 1]), (-1,[0]), ((192137/500000),[])]
def factor2 : Polynomial := [(-1,[1]), (1,[0, 1]), (-1,[0, 4]), ((184201/500000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-124477/200000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-688597/1000000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-632117/1000000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-100359/250000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-152187/250000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-371209/500000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-710641/1000000),[])]
def factor10 : Polynomial := [((520461/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor11 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-158437/250000),[])]
def factor12 : Polynomial := [(1,[5]), (-1,[0]), ((-469399/1000000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-47423/200000),[])]
def factor14 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-566683/1000000),[])]
def factor16 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-84923/125000),[])]
def factor17 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-566683/1000000),[])]
def factor18 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-572283/1000000),[])]
def factor19 : Polynomial := [((481041/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor20 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-736161/1000000),[])]
def factor21 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-37949/125000),[])]
def factor22 : Polynomial := [(-1,[4, 5]), (1,[1, 5]), (-1,[1]), ((248493/500000),[])]
def factor23 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor24 : Polynomial := [((58831/100000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, false, (192137/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,4)) ≤ (((192137/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, false, (184201/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,5)) ≤ (((184201/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (124477/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((124477/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (688597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((688597/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (632117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((632117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (100359/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((100359/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (152187/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((152187/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (371209/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((371209/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (710641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((710641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (479539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((479539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (158437/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((158437/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (469399/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((469399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (47423/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((47423/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (566683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((566683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (84923/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((84923/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (566683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((566683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (572283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((572283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (518959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((518959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (736161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((736161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (37949/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((37949/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, false, (248493/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,5,1)) ≤ (((248493/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (41169/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((41169/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((62239/500000),(255057/1000000)), ((124501/1000000),(24029/125000)), ((160777/200000),(433913/500000)), ((389071/500000),(828093/1000000)), ((555057/1000000),(72837/125000)), ((151699/200000),(432563/500000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((945671/1000000),1), ((62239/500000),(5757/31250)), ((124501/1000000),(4361/15625)), ((909343/1000000),1)]

def box0 : Box := [((62239/500000),(89997/250000)), ((124501/1000000),(68373/200000)), ((320077/500000),(13619/15625)), ((330517/500000),(847851/1000000)), ((555057/1000000),(847851/1000000)), ((585043/1000000),(435721/500000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((183747/250000),1), ((62233/500000),(9977/25000)), ((124501/1000000),(31657/55000)), ((767501/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62239/500000)⟩, ⟨1,0,false,(89997/250000)⟩, ⟨2,1,false,(68373/200000)⟩, ⟨3,3,true,(330517/500000)⟩, ⟨4,2,true,(599021/1000000)⟩, ⟨5,2,true,(320077/500000)⟩, ⟨5,13,true,(767501/1000000)⟩, ⟨6,5,true,(585043/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpmmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62239/500000),(255057/1000000)), ((124501/1000000),(68373/200000)), ((320077/500000),(13619/15625)), ((366607/500000),(13092/15625)), ((555057/1000000),(650501/1000000)), ((585043/1000000),(435721/500000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((21199/25000),1), ((62233/500000),(239103/1000000)), ((124501/1000000),(31657/55000)), ((104389/125000),1)]
def cutGroup1 : List Cut := [⟨7,3,true,(366607/500000)⟩, ⟨7,10,true,(382511/500000)⟩, ⟨7,11,false,(239103/1000000)⟩, ⟨8,10,true,(21199/25000)⟩, ⟨9,13,true,(104389/125000)⟩, ⟨10,0,false,(255057/1000000)⟩, ⟨10,3,false,(13092/15625)⟩, ⟨10,4,false,(650501/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62239/500000),(255057/1000000)), ((124501/1000000),(24029/125000)), ((100103/125000),(13619/15625)), ((151699/200000),(13092/15625)), ((555057/1000000),(650501/1000000)), ((593877/1000000),(435721/500000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((21199/25000),1), ((62239/500000),(239103/1000000)), ((124501/1000000),(189837/500000)), ((104389/125000),1)]
def cutGroup2 : List Cut := [⟨11,12,false,(198587/500000)⟩, ⟨12,5,true,(593877/1000000)⟩, ⟨13,12,false,(189837/500000)⟩, ⟨14,11,true,(62239/500000)⟩, ⟨15,1,false,(195293/1000000)⟩, ⟨15,2,true,(100103/125000)⟩, ⟨15,3,true,(151699/200000)⟩, ⟨16,1,false,(24029/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62239/500000),(255057/1000000)), ((124501/1000000),(24029/125000)), ((160777/200000),(13619/15625)), ((389071/500000),(828093/1000000)), ((555057/1000000),(72837/125000)), ((151699/200000),(435721/500000)), ((649987/1000000),(435817/500000)), ((114427/500000),(309091/500000)), ((381219/1000000),(614901/1000000)), ((47611/125000),(13121/20000)), ((937573/1000000),1), ((62239/500000),(5757/31250)), ((124501/1000000),(189837/500000)), ((909343/1000000),1)]
def cutGroup3 : List Cut := [⟨16,2,true,(160777/200000)⟩, ⟨16,13,true,(909343/1000000)⟩, ⟨17,5,true,(151699/200000)⟩, ⟨18,3,true,(389071/500000)⟩, ⟨18,10,true,(937573/1000000)⟩, ⟨18,11,false,(5757/31250)⟩, ⟨19,3,false,(828093/1000000)⟩, ⟨19,4,false,(72837/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨20,12,false,(303567/1000000)⟩, ⟨21,12,false,(4361/15625)⟩, ⟨22,5,false,(432563/500000)⟩, ⟨23,2,false,(433913/500000)⟩, ⟨23,10,true,(945671/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor24.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor24 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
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
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  exact coordinate_false p hbox hs hstate110


end Stage0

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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmpmmmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmmmmm
