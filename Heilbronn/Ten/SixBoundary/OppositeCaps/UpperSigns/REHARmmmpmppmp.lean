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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmpmppm

/-! The scalar contradiction of the RE/HA route Rmmmpmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmppmp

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

def facts : List SFact := [Bracket.fact (6,1,8) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (6,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-487052307953/7843750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((103697654629/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9552345031/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-18558579829/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((98704006709/1255000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-27062525537/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((3059845544657/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((7277/125000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9541573/125500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10814086315923/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((242725363021/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (8,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 8 9 true
          [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((33830388462609/50200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,1,8) true) :=
    Plucker.infer_sound (p := ⟨6,0,1,8,9⟩) ht18
      (by decide : Plucker.infer ⟨6,0,1,8,9⟩ tb18 = some (Bracket.fact (6,1,8) true))
  let tb19 := (Bracket.fact (6,1,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨458, false, (48384333/125500000)⟩, ⟨389, false, (33830388462609/50200000000000)⟩, ⟨369, false, (38110322142493/62750000000000)⟩, ⟨136, false, (10161662889515743/15750250000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1635603201/1968781250)⟩, ⟨24, false, (5336873022641/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (48853681251781/251000000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨34, true, (86491248848539/251000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (48384333/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((48384333/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (33830388462609/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((33830388462609/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) true (38110322142493/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 6 9 true
              [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((38110322142493/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (10161662889515743/15750250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((10161662889515743/15750250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52010516277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52010516277/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (464017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((464017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52010516277/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52010516277/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (164508751151461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164508751151461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1635603201/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1635603201/1968781250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (5336873022641/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((5336873022641/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (48853681251781/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-48853681251781/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86491248848539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86491248848539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (535983/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-535983/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (86491248848539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-86491248848539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10990483723/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10990483723/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (-1,[379, 489]), (1,[389, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 3 4 7 9
def clause : Clause := [[(-1,[347, 129]), (-1,[479, 123]), (-1,[379, 124]), (1,[349, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 7 3 4 5 9
def clause : Clause := [[(-1,[345, 279]), (-1,[459, 237]), (1,[359, 247]), (-1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (-1,[467, 139]), (1,[147, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 3 4 7 9
def clause : Clause := [[(-1,[347, 169]), (1,[479, 136]), (-1,[379, 146]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 1 3 4 7 9
def clause : Clause := [[(-1,[347, 19]), (-1,[479, 13]), (-1,[379, 14]), (1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (-1,[349, 257]), (1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 7 0 5 1 9
def clause : Clause := [[(1,[15, 679]), (-1,[159, 67]), (-1,[19, 567]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 9 0 4 7 8
def clause : Clause := [[(-1,[47, 389]), (-1,[478, 39]), (1,[78, 349]), (-1,[48, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 1 7 3 4 5 9
def clause : Clause := [[(-1,[345, 179]), (-1,[459, 137]), (-1,[359, 147]), (1,[349, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,4,6,9⟩
def clause : Clause := [[(-1,[34, 369]), (1,[36, 349]), (-1,[39, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 7 0 2 1 9
def clause : Clause := [[(-1,[12, 579]), (-1,[129, 57]), (-1,[19, 257]), (1,[29, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(-1,[234, 689]), (1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (-1,[379, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 9 2 4 7 8
def clause : Clause := [[(-1,[247, 389]), (-1,[478, 239]), (1,[278, 349]), (-1,[248, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (-1,[167, 234]), (1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 4 2 6 8 9
def clause : Clause := [[(1,[268, 349]), (-1,[689, 234]), (-1,[289, 346]), (-1,[269, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (-1,[359, 246]), (1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 5 1 2 3 4 9
def clause : Clause := [[(-1,[234, 159]), (-1,[349, 125]), (1,[249, 135]), (-1,[239, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 5 7 0 2 3 4
def clause : Clause := [[(-1,[23, 457]), (-1,[234, 57]), (-1,[34, 257]), (1,[24, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 1 7 2 5 6 9
def clause : Clause := [[(-1,[256, 179]), (-1,[569, 127]), (1,[269, 157]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,2,4,5,9⟩
def clause : Clause := [[(-1,[234, 359]), (1,[235, 349]), (-1,[239, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [[(-1,[24, 369]), (1,[249, 36]), (-1,[49, 236]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 3) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 54, 45], ⟨469, false, (453551/1000000)⟩⟩, ⟨.polynomial 1, [85, 65, 82, 68, 25], ⟨123, true, (22279/200000)⟩⟩, ⟨.polynomial 2, [86, 58, 80, 69, 25], ⟨235, true, (211233/1000000)⟩⟩, ⟨.polynomial 3, [82, 52, 81, 57, 11], ⟨36, true, (176487/1000000)⟩⟩, ⟨.polynomial 4, [59, 48, 57, 52, 10], ⟨137, true, (10961/100000)⟩⟩, ⟨.polynomial 5, [69, 59, 68, 60, 21], ⟨146, true, (86659/500000)⟩⟩, ⟨.polynomial 6, [73, 45, 70, 57, 13], ⟨249, true, (453989/1000000)⟩⟩, ⟨.polynomial 7, [70, 58, 0, 61, 23], ⟨469, true, (40441/250000)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (40441/250000)⟩, ⟨249, true, (453989/1000000)⟩, ⟨146, true, (86659/500000)⟩, ⟨137, true, (10961/100000)⟩, ⟨36, true, (176487/1000000)⟩, ⟨235, true, (211233/1000000)⟩, ⟨123, true, (22279/200000)⟩, ⟨469, false, (453551/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 63, 84, 6, 21], ⟨13, true, (21819/200000)⟩⟩, ⟨.polynomial 9, [0, 48, 80, 64, 28], ⟨139, true, (24797/250000)⟩⟩, ⟨.polynomial 10, [60, 41, 5, 44, 14], ⟨157, true, (110327/1000000)⟩⟩, ⟨.polynomial 11, [74, 56, 69, 65, 10], ⟨236, true, (114417/1000000)⟩⟩, ⟨.polynomial 12, [63, 45, 2, 52, 17], ⟨149, true, (19593/200000)⟩⟩, ⟨.polynomial 13, [64, 38, 57, 48, 15], ⟨479, true, (67137/500000)⟩⟩, ⟨.polynomial 14, [56, 98, 63, 97, 68, 96, 22], ⟨26, true, (109521/1000000)⟩⟩, ⟨.polynomial 15, [68, 75, 1, 13, 59, 79, 21], ⟨127, true, (109927/1000000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (109927/1000000)⟩, ⟨26, true, (109521/1000000)⟩, ⟨479, true, (67137/500000)⟩, ⟨149, true, (19593/200000)⟩, ⟨236, true, (114417/1000000)⟩, ⟨157, true, (110327/1000000)⟩, ⟨139, true, (24797/250000)⟩, ⟨13, true, (21819/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 73, 56, 82, 67, 77, 21], ⟨247, true, (131659/1000000)⟩⟩, ⟨.polynomial 17, [43, 96, 85, 71, 86, 69, 23], ⟨68, true, (50839/500000)⟩⟩, ⟨.polynomial 18, [44, 73, 46, 72, 48, 70, 24], ⟨168, true, (99133/1000000)⟩⟩, ⟨.polynomial 19, [13, 63, 50, 70, 57, 9, 22], ⟨147, true, (73999/500000)⟩⟩, ⟨.polynomial 20, [17, 0, 81, 75, 86, 63, 33], ⟨357, true, (15301/125000)⟩⟩, ⟨.polynomial 21, [105, 63, 99, 84, 103, 75, 36], ⟨46, true, (112143/1000000)⟩⟩, ⟨.polynomial 22, [75, 52, 66, 16, 73, 53, 26], ⟨479, true, (82619/500000)⟩⟩, ⟨.polynomial 23, [10, 70, 13, 61, 74, 54, 30], ⟨679, true, (18911/200000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (18911/200000)⟩, ⟨479, true, (82619/500000)⟩, ⟨46, true, (112143/1000000)⟩, ⟨357, true, (15301/125000)⟩, ⟨147, true, (73999/500000)⟩, ⟨168, true, (99133/1000000)⟩, ⟨68, true, (50839/500000)⟩, ⟨247, true, (131659/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 5, 88, 70, 22, 61, 31], ⟨268, true, (20049/200000)⟩⟩, ⟨.polynomial 25, [80, 51, 12, 71, 15, 62, 31], ⟨168, true, (10039/100000)⟩⟩, ⟨.polynomial 26, [93, 55, 90, 70, 24, 3, 33], ⟨279, true, (107473/1000000)⟩⟩, ⟨.polynomial 27, [23, 5, 81], ⟨34, true, (38163/100000)⟩⟩, ⟨.polynomial 28, [103, 100, 8], ⟨14, true, (166999/500000)⟩⟩, ⟨.polynomial 29, [17, 92, 83], ⟨234, true, (300417/1000000)⟩⟩, ⟨.polynomial 30, [91, 3, 62], ⟨259, true, (293473/1000000)⟩⟩, ⟨.polynomial 31, [15, 90, 62], ⟨126, true, (295927/1000000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (295927/1000000)⟩, ⟨259, true, (293473/1000000)⟩, ⟨234, true, (300417/1000000)⟩, ⟨14, true, (166999/500000)⟩, ⟨34, true, (38163/100000)⟩, ⟨279, true, (107473/1000000)⟩, ⟨168, true, (10039/100000)⟩, ⟨268, true, (20049/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨126, true, (295927/1000000)⟩, ⟨259, true, (293473/1000000)⟩, ⟨234, true, (300417/1000000)⟩, ⟨14, true, (166999/500000)⟩, ⟨34, true, (38163/100000)⟩, ⟨279, true, (107473/1000000)⟩, ⟨168, true, (10039/100000)⟩, ⟨268, true, (20049/200000)⟩, ⟨679, true, (18911/200000)⟩, ⟨479, true, (82619/500000)⟩, ⟨46, true, (112143/1000000)⟩, ⟨357, true, (15301/125000)⟩, ⟨147, true, (73999/500000)⟩, ⟨68, true, (50839/500000)⟩, ⟨247, true, (131659/1000000)⟩, ⟨127, true, (109927/1000000)⟩, ⟨26, true, (109521/1000000)⟩, ⟨149, true, (19593/200000)⟩, ⟨157, true, (110327/1000000)⟩, ⟨139, true, (24797/250000)⟩, ⟨469, true, (40441/250000)⟩, ⟨146, true, (86659/500000)⟩, ⟨137, true, (10961/100000)⟩, ⟨36, true, (176487/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (48384333/125500000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1635603201/1968781250)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86491248848539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10990483723/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 22, 24, 26, 27, 28, 32, 33, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 63, 65, 68, 69, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 86, 87, 88, 92, 93, 94, 95, 96, 97, 102, 103, 104, 105, 106, 107, 109, 110, 112, 113, 114, 115, 116] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [28, 60, 51], ⟨359, true, (322983/1000000)⟩⟩, ⟨.polynomial 33, [23, 58, 48], ⟨136, true, (29561/100000)⟩⟩, ⟨.polynomial 34, [59, 57, 10], ⟨369, true, (56111/200000)⟩⟩, ⟨.polynomial 35, [6, 43], ⟨15, true, (30003/250000)⟩⟩, ⟨.polynomial 36, [53, 29], ⟨578, true, (86927/500000)⟩⟩, ⟨.polynomial 37, [7], ⟨123, true, (300417/1000000)⟩⟩, ⟨.polynomial 38, [2], ⟨13, true, (30003/250000)⟩⟩, ⟨.polynomial 39, [70], ⟨145, false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨13, true, (30003/250000)⟩, ⟨123, true, (300417/1000000)⟩, ⟨578, true, (86927/500000)⟩, ⟨15, true, (30003/250000)⟩, ⟨369, true, (56111/200000)⟩, ⟨136, true, (29561/100000)⟩, ⟨359, true, (322983/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [72], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [52, 71, 19, 32, 50, 48], ⟨16, false, (328071/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [50, 62, 85, 86, 14, 88], ⟨37, true, (32551/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [51, 63, 86, 87, 83, 28, 59], ⟨179, true, (11713/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [51, 24, 85, 88, 28, 80, 12], ⟨267, true, (12131/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 63, 26, 23, 96, 15, 83], ⟨236, true, (7563/62500)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [4, 61, 85, 87, 91, 68, 67], ⟨457, true, (123687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 77, 83, 1, 94, 4, 91], ⟨67, true, (49121/500000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (49121/500000)⟩, ⟨457, true, (123687/1000000)⟩, ⟨236, true, (7563/62500)⟩, ⟨267, true, (12131/100000)⟩, ⟨179, true, (11713/125000)⟩, ⟨37, true, (32551/250000)⟩, ⟨16, false, (328071/500000)⟩, ⟨135, false, (721/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [52, 78, 84, 2, 50, 47], ⟨269, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [53, 79, 85, 3, 11, 44], ⟨136, false, (293573/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [54, 80, 86, 4, 85, 77, 72], ⟨156, true, (212781/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [55, 81, 87, 5, 20, 18, 70], ⟨569, true, (19207/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 32, 35, 34, 21, 71, 68], ⟨579, true, (2537/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [53, 71, 28, 89, 87, 6, 16], ⟨567, true, (54527/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [52, 40, 37, 88, 90, 75, 43], ⟨467, true, (102039/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [52, 2, 28, 89, 25, 87, 83], ⟨347, true, (333863/1000000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (333863/1000000)⟩, ⟨467, true, (102039/1000000)⟩, ⟨567, true, (54527/500000)⟩, ⟨579, true, (2537/20000)⟩, ⟨569, true, (19207/125000)⟩, ⟨156, true, (212781/1000000)⟩, ⟨136, false, (293573/500000)⟩, ⟨269, false, (735583/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [53, 3, 29, 90, 10, 82, 21], ⟨367, true, (60441/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [53, 78, 83, 87, 108, 107, 106], ⟨26, true, (146603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [54, 79, 84, 88, 30, 104], ⟨36, true, (183911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, false⟩, [54, 48, 25, 89, 53, 46], ⟨369, false, (141047/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 37, 83, 4, 22, 97, 93], ⟨127, true, (92209/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [55, 38, 84, 5, 92, 48], ⟨137, true, (118293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 4,9, true⟩, [56, 39, 85, 6, 56], ⟨479, false, (12459/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [22, 49, 1, 42, 114, 112, 111], ⟨27, true, (30879/250000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (30879/250000)⟩, ⟨479, false, (12459/31250)⟩, ⟨137, true, (118293/1000000)⟩, ⟨127, true, (92209/500000)⟩, ⟨369, false, (141047/250000)⟩, ⟨36, true, (183911/1000000)⟩, ⟨26, true, (146603/1000000)⟩, ⟨367, true, (60441/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨27, true, (30879/250000)⟩, ⟨479, false, (12459/31250)⟩, ⟨137, true, (118293/1000000)⟩, ⟨127, true, (92209/500000)⟩, ⟨369, false, (141047/250000)⟩, ⟨36, true, (183911/1000000)⟩, ⟨26, true, (146603/1000000)⟩, ⟨367, true, (60441/500000)⟩, ⟨347, true, (333863/1000000)⟩, ⟨467, true, (102039/1000000)⟩, ⟨567, true, (54527/500000)⟩, ⟨569, true, (19207/125000)⟩, ⟨156, true, (212781/1000000)⟩, ⟨136, false, (293573/500000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨67, true, (49121/500000)⟩, ⟨267, true, (12131/100000)⟩, ⟨179, true, (11713/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (30003/250000)⟩, ⟨123, true, (300417/1000000)⟩, ⟨15, true, (30003/250000)⟩, ⟨359, true, (322983/1000000)⟩, ⟨234, true, (300417/1000000)⟩, ⟨168, true, (10039/100000)⟩, ⟨679, true, (18911/200000)⟩, ⟨46, true, (112143/1000000)⟩, ⟨147, true, (73999/500000)⟩, ⟨149, true, (19593/200000)⟩, ⟨139, true, (24797/250000)⟩, ⟨469, true, (40441/250000)⟩, ⟨146, true, (86659/500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 20, 23, 24, 25, 26, 28, 31, 34, 38, 40, 42, 44, 49, 51, 52, 53, 56, 58, 59, 60, 61, 63, 65, 67, 68, 69, 71, 72, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104, 106, 107, 108, 110, 112, 113, 115] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 49, 7, 2, 62, 54, 53], ⟨457, true, (128741/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [14, 50, 8, 3, 60, 30, 32], ⟨479, true, (102613/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 51, 9, 4, 25, 52, 13], ⟨579, true, (8853/62500)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [7, 29, 58, 10, 23, 72, 71], ⟨17, true, (128187/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [37, 29, 55, 36, 28, 25, 71], ⟨236, true, (14627/100000)⟩⟩, ⟨.polynomial 41, [79, 49], ⟨24, true, (36027/200000)⟩⟩, ⟨.polynomial 42, [15, 55], ⟨134, true, (701889/1000000)⟩⟩, ⟨.polynomial 43, [16, 33], ⟨349, true, (175861/250000)⟩⟩]
def state8 : List Endpoint := [⟨349, true, (175861/250000)⟩, ⟨134, true, (701889/1000000)⟩, ⟨24, true, (36027/200000)⟩, ⟨236, true, (14627/100000)⟩, ⟨17, true, (128187/1000000)⟩, ⟨579, true, (8853/62500)⟩, ⟨479, true, (102613/500000)⟩, ⟨457, true, (128741/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [42, 17], ⟨679, false, (108331/500000)⟩⟩, ⟨.polynomial 44, [9, 79, 73], ⟨25, true, (77379/250000)⟩⟩, ⟨.polynomial 45, [15, 37, 71], ⟨34, true, (194527/500000)⟩⟩, ⟨.polynomial 46, [82, 81, 10], ⟨45, true, (314741/1000000)⟩⟩, ⟨.polynomial 47, [83, 8, 40], ⟨14, true, (73837/200000)⟩⟩, ⟨.polynomial 48, [8, 78, 74], ⟨234, true, (33227/100000)⟩⟩, ⟨.polynomial 49, [17, 30, 63], ⟨126, true, (49841/125000)⟩⟩, ⟨.polynomial 50, [49, 70, 13], ⟨347, false, (21093/40000)⟩⟩]
def state9 : List Endpoint := [⟨347, false, (21093/40000)⟩, ⟨126, true, (49841/125000)⟩, ⟨234, true, (33227/100000)⟩, ⟨14, true, (73837/200000)⟩, ⟨45, true, (314741/1000000)⟩, ⟨34, true, (194527/500000)⟩, ⟨25, true, (77379/250000)⟩, ⟨679, false, (108331/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [18, 23, 65], ⟨136, true, (13287/40000)⟩⟩, ⟨.polynomial 52, [26, 68, 65], ⟨478, true, (288039/1000000)⟩⟩, ⟨.polynomial 3, [7, 75, 90, 79, 54], ⟨36, true, (185399/1000000)⟩⟩, ⟨.polynomial 53, [5, 2, 40, 80, 54], ⟨236, true, (157799/1000000)⟩⟩, ⟨.polynomial 54, [6, 22, 41, 28, 55], ⟨237, true, (79637/500000)⟩⟩, ⟨.polynomial 55, [7, 51, 42, 13, 56], ⟨239, true, (55741/200000)⟩⟩, ⟨.polynomial 4, [15, 77, 30, 52, 56], ⟨137, true, (59591/500000)⟩⟩, ⟨.polynomial 5, [89, 84, 88, 16, 64], ⟨146, true, (17443/100000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (17443/100000)⟩, ⟨137, true, (59591/500000)⟩, ⟨239, true, (55741/200000)⟩, ⟨237, true, (79637/500000)⟩, ⟨236, true, (157799/1000000)⟩, ⟨36, true, (185399/1000000)⟩, ⟨478, true, (288039/1000000)⟩, ⟨136, true, (13287/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [12, 74, 46, 76, 43], ⟨59, true, (13213/100000)⟩⟩, ⟨.polynomial 8, [98, 18, 12, 46, 64], ⟨13, true, (201011/1000000)⟩⟩, ⟨.polynomial 9, [0, 55, 94, 19, 69], ⟨139, true, (2821/25000)⟩⟩, ⟨.polynomial 57, [20, 77, 0, 81, 45], ⟨149, true, (13733/125000)⟩⟩, ⟨.polynomial 10, [86, 77, 5, 40, 41], ⟨157, true, (128087/1000000)⟩⟩, ⟨.polynomial 58, [37, 75, 84, 11, 30], ⟨378, true, (36267/250000)⟩⟩, ⟨.polynomial 59, [38, 98, 28, 4, 85, 17, 64], ⟨17, true, (129169/1000000)⟩⟩, ⟨.polynomial 60, [17, 0, 24, 31, 52, 102, 70], ⟨37, true, (22469/125000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (22469/125000)⟩, ⟨17, true, (129169/1000000)⟩, ⟨378, true, (36267/250000)⟩, ⟨157, true, (128087/1000000)⟩, ⟨149, true, (13733/125000)⟩, ⟨139, true, (2821/25000)⟩, ⟨13, true, (201011/1000000)⟩, ⟨59, true, (13213/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [94, 17, 86, 12, 90, 97, 67], ⟨256, true, (103013/500000)⟩⟩, ⟨.polynomial 62, [95, 36, 87, 12, 26, 97, 51], ⟨247, true, (189181/1000000)⟩⟩, ⟨.polynomial 63, [1, 11, 44, 55, 98, 17, 52], ⟨267, true, (122341/1000000)⟩⟩, ⟨.polynomial 19, [11, 90, 84, 27, 44, 8, 39], ⟨147, true, (33023/200000)⟩⟩, ⟨.polynomial 21, [111, 89, 108, 101, 26, 97, 76], ⟨46, true, (14489/125000)⟩⟩, ⟨.polynomial 64, [23, 34, 29, 101, 15, 36, 75], ⟨357, true, (21159/125000)⟩⟩, ⟨.polynomial 65, [88, 53, 106, 48, 13, 87, 29], ⟨15, true, (29139/200000)⟩⟩, ⟨.polynomial 23, [11, 46, 12, 48, 31, 88, 74], ⟨679, true, (102927/1000000)⟩⟩]
def state12 : List Endpoint := [⟨679, true, (102927/1000000)⟩, ⟨15, true, (29139/200000)⟩, ⟨357, true, (21159/125000)⟩, ⟨46, true, (14489/125000)⟩, ⟨147, true, (33023/200000)⟩, ⟨267, true, (122341/1000000)⟩, ⟨247, true, (189181/1000000)⟩, ⟨256, true, (103013/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨679, true, (102927/1000000)⟩, ⟨15, true, (29139/200000)⟩, ⟨357, true, (21159/125000)⟩, ⟨46, true, (14489/125000)⟩, ⟨147, true, (33023/200000)⟩, ⟨267, true, (122341/1000000)⟩, ⟨247, true, (189181/1000000)⟩, ⟨37, true, (22469/125000)⟩, ⟨17, true, (129169/1000000)⟩, ⟨378, true, (36267/250000)⟩, ⟨157, true, (128087/1000000)⟩, ⟨149, true, (13733/125000)⟩, ⟨139, true, (2821/25000)⟩, ⟨13, true, (201011/1000000)⟩, ⟨137, true, (59591/500000)⟩, ⟨239, true, (55741/200000)⟩, ⟨236, true, (157799/1000000)⟩, ⟨36, true, (185399/1000000)⟩, ⟨347, false, (21093/40000)⟩, ⟨234, true, (33227/100000)⟩, ⟨34, true, (194527/500000)⟩, ⟨25, true, (77379/250000)⟩, ⟨349, true, (175861/250000)⟩, ⟨134, true, (701889/1000000)⟩, ⟨24, true, (36027/200000)⟩, ⟨579, true, (8853/62500)⟩, ⟨479, true, (102613/500000)⟩, ⟨457, true, (128741/1000000)⟩, ⟨127, true, (92209/500000)⟩, ⟨26, true, (146603/1000000)⟩, ⟨367, true, (60441/500000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨179, true, (11713/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (300417/1000000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535983/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 24, 26, 29, 30, 32, 33, 34, 37, 38, 39, 43, 46, 47, 54, 57, 58, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [20, 49, 70, 57, 7, 52, 18], ⟨68, true, (116717/1000000)⟩⟩, ⟨.polynomial 67, [72, 33, 2, 57, 14, 26, 34], ⟨79, true, (63971/500000)⟩⟩, ⟨.polynomial 26, [21, 34, 68, 58, 36, 28, 38], ⟨279, true, (162733/1000000)⟩⟩, ⟨.polynomial 27, [20, 6, 64], ⟨34, true, (394311/1000000)⟩⟩, ⟨.polynomial 28, [74, 12, 8], ⟨14, true, (96821/250000)⟩⟩, ⟨.polynomial 68, [8, 4, 57], ⟨48, true, (325629/1000000)⟩⟩, ⟨.polynomial 29, [22, 71, 67], ⟨234, true, (343799/1000000)⟩⟩, ⟨.polynomial 69, [13, 35, 11], ⟨124, true, (269357/500000)⟩⟩]
def state13 : List Endpoint := [⟨124, true, (269357/500000)⟩, ⟨234, true, (343799/1000000)⟩, ⟨48, true, (325629/1000000)⟩, ⟨14, true, (96821/250000)⟩, ⟨34, true, (394311/1000000)⟩, ⟨279, true, (162733/1000000)⟩, ⟨79, true, (63971/500000)⟩, ⟨68, true, (116717/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [14, 5, 34], ⟨249, true, (27857/50000)⟩⟩, ⟨.polynomial 30, [73, 6, 34], ⟨259, true, (397381/1000000)⟩⟩, ⟨.polynomial 31, [38, 15, 60], ⟨126, true, (399759/1000000)⟩⟩, ⟨.polynomial 71, [13, 67, 36], ⟨359, true, (5049/12500)⟩⟩, ⟨.polynomial 33, [26, 42, 62], ⟨136, true, (41633/125000)⟩⟩, ⟨.polynomial 34, [43, 69, 13], ⟨369, true, (316809/1000000)⟩⟩, ⟨.polynomial 72, [23, 70, 61], ⟨389, true, (82767/250000)⟩⟩, ⟨.polynomial 37, [8], ⟨123, true, (343799/1000000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (343799/1000000)⟩, ⟨389, true, (82767/250000)⟩, ⟨369, true, (316809/1000000)⟩, ⟨136, true, (41633/125000)⟩, ⟨359, true, (5049/12500)⟩, ⟨126, true, (399759/1000000)⟩, ⟨259, true, (397381/1000000)⟩, ⟨249, true, (27857/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [61, 43, 85, 86, 84, 27, 67], ⟨179, true, (2981/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [61, 21, 25, 87, 46, 82, 6], ⟨267, true, (142641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 79, 83, 34, 2, 54], ⟨136, false, (581033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [61, 80, 84, 35, 34, 54], ⟨369, false, (27681/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [62, 81, 85, 36, 12, 43], ⟨146, true, (34963/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [63, 82, 86, 37, 12, 43], ⟨469, true, (17763/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [64, 83, 87, 38, 12, 10, 75], ⟨569, true, (89851/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 27, 51, 29, 13, 76, 74], ⟨579, true, (150339/1000000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (150339/1000000)⟩, ⟨569, true, (89851/500000)⟩, ⟨469, true, (17763/100000)⟩, ⟨146, true, (34963/200000)⟩, ⟨369, false, (27681/50000)⟩, ⟨136, false, (581033/1000000)⟩, ⟨267, true, (142641/1000000)⟩, ⟨179, true, (2981/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [62, 0, 21, 88, 17, 86, 46], ⟨347, true, (344359/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [63, 1, 22, 89, 41, 83, 11], ⟨367, true, (133579/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [64, 2, 23, 90, 91, 80, 4], ⟨467, true, (25863/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [64, 81, 85, 88, 100, 51, 48], ⟨26, true, (76929/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [65, 82, 86, 89, 24, 99], ⟨36, true, (46613/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [65, 8, 16, 90, 22, 13], ⟨236, true, (2089/12500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [65, 56, 86, 5, 43, 25, 98], ⟨17, true, (76501/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 57, 87, 6, 15, 23, 94], ⟨127, true, (205557/1000000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (205557/1000000)⟩, ⟨17, true, (76501/500000)⟩, ⟨236, true, (2089/12500)⟩, ⟨36, true, (46613/250000)⟩, ⟨26, true, (76929/500000)⟩, ⟨467, true, (25863/250000)⟩, ⟨367, true, (133579/1000000)⟩, ⟨347, true, (344359/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨127, true, (205557/1000000)⟩, ⟨17, true, (76501/500000)⟩, ⟨236, true, (2089/12500)⟩, ⟨36, true, (46613/250000)⟩, ⟨26, true, (76929/500000)⟩, ⟨467, true, (25863/250000)⟩, ⟨367, true, (133579/1000000)⟩, ⟨347, true, (344359/1000000)⟩, ⟨569, true, (89851/500000)⟩, ⟨469, true, (17763/100000)⟩, ⟨369, false, (27681/50000)⟩, ⟨136, false, (581033/1000000)⟩, ⟨267, true, (142641/1000000)⟩, ⟨179, true, (2981/31250)⟩, ⟨123, true, (343799/1000000)⟩, ⟨389, true, (82767/250000)⟩, ⟨359, true, (5049/12500)⟩, ⟨48, true, (325629/1000000)⟩, ⟨79, true, (63971/500000)⟩, ⟨679, true, (102927/1000000)⟩, ⟨357, true, (21159/125000)⟩, ⟨46, true, (14489/125000)⟩, ⟨147, true, (33023/200000)⟩, ⟨247, true, (189181/1000000)⟩, ⟨157, true, (128087/1000000)⟩, ⟨149, true, (13733/125000)⟩, ⟨139, true, (2821/25000)⟩, ⟨25, true, (77379/250000)⟩, ⟨349, true, (175861/250000)⟩, ⟨134, true, (701889/1000000)⟩, ⟨479, true, (102613/500000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 20, 26, 30, 32, 34, 35, 36, 38, 42, 43, 44, 53, 54, 55, 58, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [33, 30, 54, 7, 29, 26], ⟨137, true, (126137/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,8, false⟩, [34, 31, 55, 8, 59, 16], ⟨378, true, (148573/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [34, 26, 1, 22, 72, 29, 71], ⟨27, true, (65439/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [14, 51, 9, 2, 63, 56, 55], ⟨457, true, (16223/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 52, 10, 3, 32, 29, 13], ⟨479, true, (219583/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 53, 11, 4, 21, 54, 13], ⟨579, true, (161587/1000000)⟩⟩, ⟨.polynomial 41, [33, 49], ⟨24, true, (199837/1000000)⟩⟩, ⟨.polynomial 42, [12, 55], ⟨134, true, (351651/500000)⟩⟩]
def state17 : List Endpoint := [⟨134, true, (351651/500000)⟩, ⟨24, true, (199837/1000000)⟩, ⟨579, true, (161587/1000000)⟩, ⟨479, true, (219583/1000000)⟩, ⟨457, true, (16223/125000)⟩, ⟨27, true, (65439/500000)⟩, ⟨378, true, (148573/1000000)⟩, ⟨137, true, (126137/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [13, 27], ⟨349, true, (713229/1000000)⟩⟩, ⟨.polynomial 44, [6, 75, 71], ⟨25, true, (158439/500000)⟩⟩, ⟨.polynomial 45, [13, 31, 69], ⟨34, true, (98841/250000)⟩⟩, ⟨.polynomial 47, [78, 12, 33], ⟨14, true, (411117/1000000)⟩⟩, ⟨.polynomial 73, [79, 30, 7], ⟨49, true, (17621/40000)⟩⟩, ⟨.polynomial 48, [15, 76, 72], ⟨234, true, (2207/6250)⟩⟩, ⟨.polynomial 74, [37, 14, 36], ⟨124, true, (559853/1000000)⟩⟩, ⟨.polynomial 49, [15, 27, 63], ⟨126, true, (220599/500000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (220599/500000)⟩, ⟨124, true, (559853/1000000)⟩, ⟨234, true, (2207/6250)⟩, ⟨49, true, (17621/40000)⟩, ⟨14, true, (411117/1000000)⟩, ⟨34, true, (98841/250000)⟩, ⟨25, true, (158439/500000)⟩, ⟨349, true, (713229/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 75, [36, 70, 10], ⟨359, true, (423859/1000000)⟩⟩, ⟨.polynomial 51, [16, 23, 65], ⟨136, true, (88179/250000)⟩⟩, ⟨.polynomial 76, [16, 72, 63], ⟨389, true, (334573/1000000)⟩⟩, ⟨.polynomial 52, [24, 69, 66], ⟨478, true, (72363/250000)⟩⟩, ⟨.polynomial 3, [9, 76, 88, 79, 55], ⟨36, true, (23333/125000)⟩⟩, ⟨.polynomial 53, [7, 3, 35, 80, 55], ⟨236, true, (8929/50000)⟩⟩, ⟨.polynomial 54, [8, 21, 36, 29, 56], ⟨237, true, (18589/100000)⟩⟩, ⟨.polynomial 55, [9, 49, 37, 14, 57], ⟨239, true, (16261/50000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (16261/50000)⟩, ⟨237, true, (18589/100000)⟩, ⟨236, true, (8929/50000)⟩, ⟨36, true, (23333/125000)⟩, ⟨478, true, (72363/250000)⟩, ⟨389, true, (334573/1000000)⟩, ⟨136, true, (88179/250000)⟩, ⟨359, true, (423859/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 4, [16, 78, 31, 50, 57], ⟨137, true, (15787/125000)⟩⟩, ⟨.polynomial 5, [10, 84, 88, 17, 65], ⟨146, true, (22249/125000)⟩⟩, ⟨.polynomial 8, [95, 18, 14, 40, 64], ⟨13, true, (235881/1000000)⟩⟩, ⟨.polynomial 9, [0, 52, 92, 19, 69], ⟨139, true, (121279/1000000)⟩⟩, ⟨.polynomial 57, [20, 77, 0, 81, 60], ⟨149, true, (27873/250000)⟩⟩, ⟨.polynomial 60, [15, 30, 21, 26, 43, 96, 67], ⟨37, true, (3174/15625)⟩⟩, ⟨.polynomial 77, [19, 91, 21, 99, 17, 44, 68], ⟨39, true, (290419/1000000)⟩⟩, ⟨.polynomial 62, [91, 31, 84, 8, 23, 93, 63], ⟨247, true, (101051/500000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (101051/500000)⟩, ⟨39, true, (290419/1000000)⟩, ⟨37, true, (3174/15625)⟩, ⟨149, true, (27873/250000)⟩, ⟨139, true, (121279/1000000)⟩, ⟨13, true, (235881/1000000)⟩, ⟨146, true, (22249/125000)⟩, ⟨137, true, (15787/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 78, [99, 13, 12, 1, 49, 86, 65], ⟨78, true, (88099/500000)⟩⟩, ⟨.polynomial 19, [7, 87, 81, 24, 38, 5, 43], ⟨147, true, (86187/500000)⟩⟩, ⟨.polynomial 21, [104, 86, 102, 97, 24, 93, 73], ⟨46, true, (116821/1000000)⟩⟩, ⟨.polynomial 64, [21, 29, 26, 97, 11, 31, 72], ⟨357, true, (47233/250000)⟩⟩, ⟨.polynomial 79, [96, 49, 87, 11, 19, 2, 69], ⟨157, true, (134967/1000000)⟩⟩, ⟨.polynomial 23, [8, 43, 9, 42, 28, 85, 71], ⟨679, true, (53491/500000)⟩⟩, ⟨.polynomial 80, [27, 51, 26, 92, 11, 33, 72], ⟨79, true, (9109/62500)⟩⟩, ⟨.polynomial 26, [25, 52, 24, 93, 53, 34, 73], ⟨279, true, (45991/250000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (45991/250000)⟩, ⟨79, true, (9109/62500)⟩, ⟨679, true, (53491/500000)⟩, ⟨157, true, (134967/1000000)⟩, ⟨357, true, (47233/250000)⟩, ⟨46, true, (116821/1000000)⟩, ⟨147, true, (86187/500000)⟩, ⟨78, true, (88099/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (45991/250000)⟩, ⟨79, true, (9109/62500)⟩, ⟨679, true, (53491/500000)⟩, ⟨157, true, (134967/1000000)⟩, ⟨357, true, (47233/250000)⟩, ⟨46, true, (116821/1000000)⟩, ⟨147, true, (86187/500000)⟩, ⟨78, true, (88099/500000)⟩, ⟨247, true, (101051/500000)⟩, ⟨39, true, (290419/1000000)⟩, ⟨37, true, (3174/15625)⟩, ⟨149, true, (27873/250000)⟩, ⟨139, true, (121279/1000000)⟩, ⟨13, true, (235881/1000000)⟩, ⟨137, true, (15787/125000)⟩, ⟨236, true, (8929/50000)⟩, ⟨36, true, (23333/125000)⟩, ⟨126, true, (220599/500000)⟩, ⟨25, true, (158439/500000)⟩, ⟨349, true, (713229/1000000)⟩, ⟨134, true, (351651/500000)⟩, ⟨24, true, (199837/1000000)⟩, ⟨579, true, (161587/1000000)⟩, ⟨479, true, (219583/1000000)⟩, ⟨27, true, (65439/500000)⟩, ⟨127, true, (205557/1000000)⟩, ⟨17, true, (76501/500000)⟩, ⟨26, true, (76929/500000)⟩, ⟨367, true, (133579/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164508751151461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 24, 30, 31, 32, 33, 34, 35, 37, 40, 41, 44, 46, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [16, 5, 57], ⟨34, true, (79297/200000)⟩⟩, ⟨.polynomial 28, [66, 27, 7], ⟨14, true, (52297/125000)⟩⟩, ⟨.polynomial 81, [9, 3, 45], ⟨89, true, (207471/500000)⟩⟩, ⟨.polynomial 29, [18, 64, 60], ⟨234, true, (18229/50000)⟩⟩, ⟨.polynomial 69, [12, 29, 10], ⟨124, true, (580033/1000000)⟩⟩, ⟨.polynomial 70, [13, 5, 28], ⟨249, true, (605649/1000000)⟩⟩, ⟨.polynomial 30, [66, 6, 28], ⟨259, true, (438551/1000000)⟩⟩, ⟨.polynomial 71, [11, 59, 29], ⟨359, true, (443519/1000000)⟩⟩]
def state22 : List Endpoint := [⟨359, true, (443519/1000000)⟩, ⟨259, true, (438551/1000000)⟩, ⟨249, true, (605649/1000000)⟩, ⟨124, true, (580033/1000000)⟩, ⟨234, true, (18229/50000)⟩, ⟨89, true, (207471/500000)⟩, ⟨14, true, (52297/125000)⟩, ⟨34, true, (79297/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [22, 36, 54], ⟨136, true, (2823/8000)⟩⟩, ⟨.polynomial 34, [37, 61, 11], ⟨369, true, (333561/1000000)⟩⟩, ⟨.polynomial 37, [6], ⟨123, true, (18229/50000)⟩⟩, ⟨.polynomial 39, [31], ⟨145, false, (148349/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 16, 76, 22, 75, 24, 59], ⟨179, true, (12/125)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [53, 19, 39, 78, 40, 74, 30], ⟨267, true, (9371/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 71, 75, 29, 38, 24, 79], ⟨67, true, (1779/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [53, 72, 76, 30, 4, 47], ⟨136, false, (115621/200000)⟩⟩]
def state23 : List Endpoint := [⟨136, false, (115621/200000)⟩, ⟨67, true, (1779/15625)⟩, ⟨267, true, (9371/62500)⟩, ⟨179, true, (12/125)⟩, ⟨145, false, (148349/500000)⟩, ⟨123, true, (18229/50000)⟩, ⟨369, true, (333561/1000000)⟩, ⟨136, true, (2823/8000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [54, 73, 77, 31, 11, 36], ⟨146, true, (45209/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [55, 74, 78, 32, 11, 36], ⟨469, true, (46461/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [56, 75, 79, 33, 11, 10, 67], ⟨569, true, (47771/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [53, 41, 19, 79, 15, 77, 38], ⟨347, true, (70199/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [54, 42, 20, 80, 35, 74, 10], ⟨367, true, (35269/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [55, 43, 21, 81, 82, 71, 3], ⟨467, true, (52233/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [55, 72, 76, 79, 90, 43, 40], ⟨26, true, (159283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [55, 6, 14, 80, 19, 12], ⟨236, true, (92731/500000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (92731/500000)⟩, ⟨26, true, (159283/1000000)⟩, ⟨467, true, (52233/500000)⟩, ⟨367, true, (35269/250000)⟩, ⟨347, true, (70199/200000)⟩, ⟨569, true, (47771/250000)⟩, ⟨469, true, (46461/250000)⟩, ⟨146, true, (45209/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [55, 6, 14, 81, 23, 33], ⟨36, true, (96457/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [56, 7, 15, 82, 56], ⟨369, false, (546707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 49, 78, 6, 39, 24, 89], ⟨17, true, (83829/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 50, 79, 7, 16, 22, 86], ⟨127, true, (220101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [59, 51, 80, 8, 48, 40], ⟨137, true, (130791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 4,9, true⟩, [60, 52, 81, 9, 60], ⟨479, false, (95389/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [61, 53, 82, 10, 60, 18, 77], ⟨157, false, (163559/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 34, 2, 35, 99, 49, 98], ⟨27, true, (133611/1000000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (133611/1000000)⟩, ⟨157, false, (163559/500000)⟩, ⟨479, false, (95389/250000)⟩, ⟨137, true, (130791/1000000)⟩, ⟨127, true, (220101/1000000)⟩, ⟨17, true, (83829/500000)⟩, ⟨369, false, (546707/1000000)⟩, ⟨36, true, (96457/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [16, 78, 11, 3, 90, 83, 82], ⟨457, true, (65183/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [17, 79, 12, 4, 52, 44, 15], ⟨479, true, (45023/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 80, 13, 5, 26, 81, 15], ⟨579, true, (85789/500000)⟩⟩, ⟨.polynomial 41, [53, 76], ⟨24, true, (20459/100000)⟩⟩, ⟨.polynomial 42, [14, 82], ⟨134, true, (176079/250000)⟩⟩, ⟨.polynomial 43, [15, 39], ⟨349, true, (359149/500000)⟩⟩, ⟨.polynomial 44, [6, 102, 98], ⟨25, true, (319611/1000000)⟩⟩, ⟨.polynomial 45, [14, 44, 96], ⟨34, true, (80547/200000)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (80547/200000)⟩, ⟨25, true, (319611/1000000)⟩, ⟨349, true, (359149/500000)⟩, ⟨134, true, (176079/250000)⟩, ⟨24, true, (20459/100000)⟩, ⟨579, true, (85789/500000)⟩, ⟨479, true, (45023/200000)⟩, ⟨457, true, (65183/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨34, true, (80547/200000)⟩, ⟨25, true, (319611/1000000)⟩, ⟨349, true, (359149/500000)⟩, ⟨134, true, (176079/250000)⟩, ⟨24, true, (20459/100000)⟩, ⟨579, true, (85789/500000)⟩, ⟨479, true, (45023/200000)⟩, ⟨457, true, (65183/500000)⟩, ⟨27, true, (133611/1000000)⟩, ⟨157, false, (163559/500000)⟩, ⟨479, false, (95389/250000)⟩, ⟨137, true, (130791/1000000)⟩, ⟨127, true, (220101/1000000)⟩, ⟨17, true, (83829/500000)⟩, ⟨369, false, (546707/1000000)⟩, ⟨236, true, (92731/500000)⟩, ⟨26, true, (159283/1000000)⟩, ⟨467, true, (52233/500000)⟩, ⟨367, true, (35269/250000)⟩, ⟨347, true, (70199/200000)⟩, ⟨67, true, (1779/15625)⟩, ⟨267, true, (9371/62500)⟩, ⟨179, true, (12/125)⟩, ⟨123, true, (18229/50000)⟩, ⟨89, true, (207471/500000)⟩, ⟨79, true, (9109/62500)⟩, ⟨679, true, (53491/500000)⟩, ⟨147, true, (86187/500000)⟩, ⟨247, true, (101051/500000)⟩, ⟨39, true, (290419/1000000)⟩, ⟨149, true, (27873/250000)⟩, ⟨139, true, (121279/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 25, 26, 27, 29, 37, 41, 42, 46, 48, 49, 51, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [67, 13, 27], ⟨14, true, (54129/125000)⟩⟩, ⟨.polynomial 73, [68, 26, 7], ⟨49, true, (463859/1000000)⟩⟩, ⟨.polynomial 82, [22, 27, 28], ⟨69, true, (183291/500000)⟩⟩, ⟨.polynomial 48, [18, 66, 62], ⟨234, true, (185731/500000)⟩⟩, ⟨.polynomial 74, [32, 16, 31], ⟨124, true, (594577/1000000)⟩⟩, ⟨.polynomial 49, [17, 26, 53], ⟨126, true, (463037/1000000)⟩⟩, ⟨.polynomial 51, [17, 24, 54], ⟨136, true, (364867/1000000)⟩⟩, ⟨.polynomial 83, [25, 61, 33], ⟨369, true, (170529/500000)⟩⟩]
def state27 : List Endpoint := [⟨369, true, (170529/500000)⟩, ⟨136, true, (364867/1000000)⟩, ⟨126, true, (463037/1000000)⟩, ⟨124, true, (594577/1000000)⟩, ⟨234, true, (185731/500000)⟩, ⟨69, true, (183291/500000)⟩, ⟨49, true, (463859/1000000)⟩, ⟨14, true, (54129/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [25, 58, 55], ⟨478, true, (145233/500000)⟩⟩, ⟨.polynomial 84, [9, 1, 38, 68, 43], ⟨36, true, (199097/1000000)⟩⟩, ⟨.polynomial 53, [6, 3, 33, 69, 45], ⟨236, true, (38663/200000)⟩⟩, ⟨.polynomial 54, [7, 22, 34, 30, 46], ⟨237, true, (201427/1000000)⟩⟩, ⟨.polynomial 55, [8, 43, 35, 14, 47], ⟨239, true, (10943/31250)⟩⟩, ⟨.polynomial 5, [8, 72, 76, 16, 54], ⟨146, true, (45757/250000)⟩⟩, ⟨.polynomial 8, [83, 17, 13, 37, 53], ⟨13, true, (254851/1000000)⟩⟩, ⟨.polynomial 9, [0, 45, 80, 18, 58], ⟨139, true, (124723/1000000)⟩⟩]
def state28 : List Endpoint := [⟨139, true, (124723/1000000)⟩, ⟨13, true, (254851/1000000)⟩, ⟨146, true, (45757/250000)⟩, ⟨239, true, (10943/31250)⟩, ⟨237, true, (201427/1000000)⟩, ⟨236, true, (38663/200000)⟩, ⟨36, true, (199097/1000000)⟩, ⟨478, true, (145233/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [19, 65, 0, 69, 49], ⟨149, true, (28053/250000)⟩⟩, ⟨.polynomial 58, [36, 62, 71, 8, 27], ⟨378, true, (39087/250000)⟩⟩, ⟨.polynomial 60, [14, 31, 21, 26, 41, 85, 57], ⟨37, true, (108551/500000)⟩⟩, ⟨.polynomial 85, [41, 15, 73, 14, 3, 47, 57], ⟨137, true, (132531/1000000)⟩⟩, ⟨.polynomial 77, [20, 81, 22, 89, 18, 43, 59], ⟨39, true, (31189/100000)⟩⟩, ⟨.polynomial 62, [81, 33, 74, 9, 24, 83, 54], ⟨247, true, (105261/500000)⟩⟩, ⟨.polynomial 17, [68, 22, 46, 81, 19, 80, 56], ⟨68, true, (133409/1000000)⟩⟩, ⟨.polynomial 86, [24, 3, 85, 8, 89, 46, 56], ⟨27, true, (17331/125000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (17331/125000)⟩, ⟨68, true, (133409/1000000)⟩, ⟨247, true, (105261/500000)⟩, ⟨39, true, (31189/100000)⟩, ⟨137, true, (132531/1000000)⟩, ⟨37, true, (108551/500000)⟩, ⟨378, true, (39087/250000)⟩, ⟨149, true, (28053/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 19, [10, 78, 72, 26, 41, 8, 38], ⟨147, true, (44289/250000)⟩⟩, ⟨.polynomial 21, [95, 77, 93, 88, 26, 84, 65], ⟨46, true, (58579/500000)⟩⟩, ⟨.polynomial 87, [95, 31, 87, 92, 91, 88, 35], ⟨29, true, (101659/1000000)⟩⟩, ⟨.polynomial 64, [23, 32, 29, 89, 14, 34, 65], ⟨357, true, (201013/1000000)⟩⟩, ⟨.polynomial 23, [11, 46, 12, 45, 30, 76, 63], ⟨679, true, (109141/1000000)⟩⟩, ⟨.polynomial 80, [29, 51, 28, 83, 14, 35, 64], ⟨79, true, (155511/1000000)⟩⟩, ⟨.polynomial 26, [26, 52, 25, 84, 53, 36, 65], ⟨279, true, (197409/1000000)⟩⟩, ⟨.polynomial 88, [7, 97, 93], ⟨25, true, (40581/125000)⟩⟩]
def state30 : List Endpoint := [⟨25, true, (40581/125000)⟩, ⟨279, true, (197409/1000000)⟩, ⟨79, true, (155511/1000000)⟩, ⟨679, true, (109141/1000000)⟩, ⟨357, true, (201013/1000000)⟩, ⟨29, true, (101659/1000000)⟩, ⟨46, true, (58579/500000)⟩, ⟨147, true, (44289/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨25, true, (40581/125000)⟩, ⟨279, true, (197409/1000000)⟩, ⟨79, true, (155511/1000000)⟩, ⟨679, true, (109141/1000000)⟩, ⟨357, true, (201013/1000000)⟩, ⟨29, true, (101659/1000000)⟩, ⟨46, true, (58579/500000)⟩, ⟨147, true, (44289/250000)⟩, ⟨27, true, (17331/125000)⟩, ⟨68, true, (133409/1000000)⟩, ⟨247, true, (105261/500000)⟩, ⟨39, true, (31189/100000)⟩, ⟨137, true, (132531/1000000)⟩, ⟨37, true, (108551/500000)⟩, ⟨378, true, (39087/250000)⟩, ⟨149, true, (28053/250000)⟩, ⟨139, true, (124723/1000000)⟩, ⟨13, true, (254851/1000000)⟩, ⟨236, true, (38663/200000)⟩, ⟨36, true, (199097/1000000)⟩, ⟨126, true, (463037/1000000)⟩, ⟨349, true, (359149/500000)⟩, ⟨134, true, (176079/250000)⟩, ⟨24, true, (20459/100000)⟩, ⟨579, true, (85789/500000)⟩, ⟨479, true, (45023/200000)⟩, ⟨457, true, (65183/500000)⟩, ⟨127, true, (220101/1000000)⟩, ⟨17, true, (83829/500000)⟩, ⟨26, true, (159283/1000000)⟩, ⟨367, true, (35269/250000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464017/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 26, 34, 35, 36, 37, 38, 39, 44, 45, 48, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [19, 6, 58], ⟨34, true, (81851/200000)⟩⟩, ⟨.polynomial 28, [67, 29, 8], ⟨14, true, (218907/500000)⟩⟩, ⟨.polynomial 68, [8, 11, 51], ⟨48, true, (343567/1000000)⟩⟩, ⟨.polynomial 29, [21, 65, 61], ⟨234, true, (75863/200000)⟩⟩, ⟨.polynomial 69, [14, 31, 11], ⟨124, true, (607779/1000000)⟩⟩, ⟨.polynomial 70, [15, 6, 30], ⟨249, true, (316523/500000)⟩⟩, ⟨.polynomial 30, [67, 7, 30], ⟨259, true, (461987/1000000)⟩⟩, ⟨.polynomial 71, [11, 60, 31], ⟨359, true, (465591/1000000)⟩⟩]
def state31 : List Endpoint := [⟨359, true, (465591/1000000)⟩, ⟨259, true, (461987/1000000)⟩, ⟨249, true, (316523/500000)⟩, ⟨124, true, (607779/1000000)⟩, ⟨234, true, (75863/200000)⟩, ⟨48, true, (343567/1000000)⟩, ⟨14, true, (218907/500000)⟩, ⟨34, true, (81851/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [20, 38, 55], ⟨136, true, (366607/1000000)⟩⟩, ⟨.polynomial 34, [39, 62, 12], ⟨369, true, (343217/1000000)⟩⟩, ⟨.polynomial 72, [24, 63, 54], ⟨389, true, (85587/250000)⟩⟩, ⟨.polynomial 37, [7], ⟨123, true, (75863/200000)⟩⟩, ⟨.polynomial 39, [34], ⟨145, false, (73921/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 17, 78, 26, 77, 29, 61], ⟨179, true, (19273/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 21, 42, 80, 43, 76, 34], ⟨267, true, (19287/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [55, 73, 77, 33, 3, 49], ⟨136, false, (576029/1000000)⟩⟩]
def state32 : List Endpoint := [⟨136, false, (576029/1000000)⟩, ⟨267, true, (19287/125000)⟩, ⟨179, true, (19273/200000)⟩, ⟨145, false, (73921/250000)⟩, ⟨123, true, (75863/200000)⟩, ⟨389, true, (85587/250000)⟩, ⟨369, true, (343217/1000000)⟩, ⟨136, true, (366607/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [56, 74, 78, 34, 11, 38], ⟨146, true, (184889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [57, 75, 79, 35, 11, 38], ⟨469, true, (190419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 76, 80, 36, 79, 22, 44], ⟨567, true, (29791/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [59, 77, 81, 37, 12, 11, 69], ⟨569, true, (24687/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [56, 44, 21, 81, 16, 79, 41], ⟨347, true, (178057/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [57, 45, 22, 82, 39, 76, 11], ⟨367, true, (146761/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [58, 46, 23, 83, 84, 73, 4], ⟨467, true, (13129/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [58, 74, 78, 81, 92, 46, 23], ⟨26, true, (161793/1000000)⟩⟩]
def state33 : List Endpoint := [⟨26, true, (161793/1000000)⟩, ⟨467, true, (13129/125000)⟩, ⟨367, true, (146761/1000000)⟩, ⟨347, true, (178057/500000)⟩, ⟨569, true, (24687/125000)⟩, ⟨567, true, (29791/250000)⟩, ⟨469, true, (190419/1000000)⟩, ⟨146, true, (184889/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [58, 7, 15, 82, 20, 12], ⟨236, true, (198901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [58, 7, 15, 83, 24, 36], ⟨36, true, (1283/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [59, 8, 16, 84, 59], ⟨369, false, (135533/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 52, 80, 6, 44, 25, 91], ⟨17, true, (87989/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [61, 53, 81, 7, 16, 23, 88], ⟨127, true, (28633/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [62, 54, 82, 8, 51, 45], ⟨137, true, (133143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,8, false⟩, [63, 55, 83, 9, 87, 19], ⟨378, true, (158153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 4,9, true⟩, [64, 56, 84, 10, 64], ⟨479, false, (376437/1000000)⟩⟩]
def state34 : List Endpoint := [⟨479, false, (376437/1000000)⟩, ⟨378, true, (158153/1000000)⟩, ⟨137, true, (133143/1000000)⟩, ⟨127, true, (28633/125000)⟩, ⟨17, true, (87989/500000)⟩, ⟨369, false, (135533/250000)⟩, ⟨36, true, (1283/6250)⟩, ⟨236, true, (198901/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [65, 57, 85, 11, 64, 19, 80], ⟨157, false, (80489/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [17, 80, 11, 3, 92, 85, 84], ⟨457, true, (65401/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [18, 81, 12, 4, 55, 49, 16], ⟨479, true, (228141/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [19, 82, 13, 5, 27, 83, 15], ⟨579, true, (44327/250000)⟩⟩, ⟨.polynomial 42, [13, 83], ⟨134, true, (352441/500000)⟩⟩, ⟨.polynomial 43, [14, 40], ⟨349, true, (721023/1000000)⟩⟩, ⟨.polynomial 45, [12, 44, 96], ⟨34, true, (207719/500000)⟩⟩, ⟨.polynomial 47, [105, 11, 46], ⟨14, true, (223067/500000)⟩⟩]
def state35 : List Endpoint := [⟨14, true, (223067/500000)⟩, ⟨34, true, (207719/500000)⟩, ⟨349, true, (721023/1000000)⟩, ⟨134, true, (352441/500000)⟩, ⟨579, true, (44327/250000)⟩, ⟨479, true, (228141/1000000)⟩, ⟨457, true, (65401/500000)⟩, ⟨157, false, (80489/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨14, true, (223067/500000)⟩, ⟨34, true, (207719/500000)⟩, ⟨349, true, (721023/1000000)⟩, ⟨134, true, (352441/500000)⟩, ⟨579, true, (44327/250000)⟩, ⟨479, true, (228141/1000000)⟩, ⟨457, true, (65401/500000)⟩, ⟨157, false, (80489/250000)⟩, ⟨479, false, (376437/1000000)⟩, ⟨378, true, (158153/1000000)⟩, ⟨137, true, (133143/1000000)⟩, ⟨127, true, (28633/125000)⟩, ⟨17, true, (87989/500000)⟩, ⟨369, false, (135533/250000)⟩, ⟨236, true, (198901/1000000)⟩, ⟨26, true, (161793/1000000)⟩, ⟨467, true, (13129/125000)⟩, ⟨367, true, (146761/1000000)⟩, ⟨347, true, (178057/500000)⟩, ⟨567, true, (29791/250000)⟩, ⟨267, true, (19287/125000)⟩, ⟨179, true, (19273/200000)⟩, ⟨123, true, (75863/200000)⟩, ⟨48, true, (343567/1000000)⟩, ⟨25, true, (40581/125000)⟩, ⟨279, true, (197409/1000000)⟩, ⟨79, true, (155511/1000000)⟩, ⟨679, true, (109141/1000000)⟩, ⟨29, true, (101659/1000000)⟩, ⟨147, true, (44289/250000)⟩, ⟨27, true, (17331/125000)⟩, ⟨247, true, (105261/500000)⟩, ⟨39, true, (31189/100000)⟩, ⟨149, true, (28053/250000)⟩, ⟨139, true, (124723/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 25, 26, 28, 37, 40, 41, 42, 43, 45, 47, 48, 50, 51, 55, 56, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 73, [69, 26, 5], ⟨49, true, (119163/250000)⟩⟩, ⟨.polynomial 48, [15, 66, 62], ⟨234, true, (384901/1000000)⟩⟩, ⟨.polynomial 74, [33, 13, 31], ⟨124, true, (308371/500000)⟩⟩, ⟨.polynomial 89, [34, 28, 8], ⟨249, true, (79509/125000)⟩⟩, ⟨.polynomial 49, [15, 24, 54], ⟨126, true, (11909/25000)⟩⟩, ⟨.polynomial 51, [15, 22, 55], ⟨136, true, (46613/125000)⟩⟩, ⟨.polynomial 83, [23, 62, 33], ⟨369, true, (174451/500000)⟩⟩, ⟨.polynomial 76, [16, 63, 54], ⟨389, true, (344153/1000000)⟩⟩]
def state36 : List Endpoint := [⟨389, true, (344153/1000000)⟩, ⟨369, true, (174451/500000)⟩, ⟨136, true, (46613/125000)⟩, ⟨126, true, (11909/25000)⟩, ⟨249, true, (79509/125000)⟩, ⟨124, true, (308371/500000)⟩, ⟨234, true, (384901/1000000)⟩, ⟨49, true, (119163/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 52, [24, 60, 57], ⟨478, true, (36379/125000)⟩⟩, ⟨.polynomial 84, [10, 2, 41, 70, 46], ⟨36, true, (210711/1000000)⟩⟩, ⟨.polynomial 53, [8, 4, 32, 71, 48], ⟨236, true, (204003/1000000)⟩⟩, ⟨.polynomial 54, [9, 21, 33, 29, 49], ⟨237, true, (212581/1000000)⟩⟩, ⟨.polynomial 55, [10, 46, 34, 14, 50], ⟨239, true, (366803/1000000)⟩⟩, ⟨.polynomial 5, [10, 74, 78, 16, 56], ⟨146, true, (186231/1000000)⟩⟩, ⟨.polynomial 8, [85, 17, 14, 36, 55], ⟨13, true, (267861/1000000)⟩⟩, ⟨.polynomial 9, [0, 48, 82, 18, 60], ⟨139, true, (5079/40000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (5079/40000)⟩, ⟨13, true, (267861/1000000)⟩, ⟨146, true, (186231/1000000)⟩, ⟨239, true, (366803/1000000)⟩, ⟨237, true, (212581/1000000)⟩, ⟨236, true, (204003/1000000)⟩, ⟨36, true, (210711/1000000)⟩, ⟨478, true, (36379/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 57, [19, 67, 0, 71, 52], ⟨149, true, (112671/1000000)⟩⟩, ⟨.polynomial 58, [35, 64, 73, 8, 25], ⟨378, true, (159879/1000000)⟩⟩, ⟨.polynomial 60, [16, 30, 21, 48, 40, 87, 59], ⟨37, true, (229027/1000000)⟩⟩, ⟨.polynomial 90, [17, 86, 22, 47, 41, 18, 60], ⟨39, true, (41109/125000)⟩⟩, ⟨.polynomial 85, [41, 18, 76, 17, 4, 51, 60], ⟨137, true, (69127/500000)⟩⟩, ⟨.polynomial 61, [83, 16, 76, 10, 80, 86, 59], ⟨256, true, (237247/1000000)⟩⟩, ⟨.polynomial 62, [84, 33, 77, 10, 25, 86, 58], ⟨247, true, (107987/500000)⟩⟩, ⟨.polynomial 86, [47, 2, 87, 8, 91, 45, 59], ⟨27, true, (145729/1000000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (145729/1000000)⟩, ⟨247, true, (107987/500000)⟩, ⟨256, true, (237247/1000000)⟩, ⟨137, true, (69127/500000)⟩, ⟨39, true, (41109/125000)⟩, ⟨37, true, (229027/1000000)⟩, ⟨378, true, (159879/1000000)⟩, ⟨149, true, (112671/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 63, [2, 3, 43, 46, 88, 18, 60], ⟨267, true, (39071/250000)⟩⟩, ⟨.polynomial 78, [94, 17, 16, 5, 48, 81, 62], ⟨78, true, (19341/100000)⟩⟩, ⟨.polynomial 19, [12, 82, 76, 28, 42, 10, 39], ⟨147, true, (90117/500000)⟩⟩, ⟨.polynomial 21, [99, 81, 97, 92, 51, 88, 69], ⟨46, true, (5889/50000)⟩⟩, ⟨.polynomial 87, [99, 32, 91, 96, 95, 92, 35], ⟨29, true, (6559/62500)⟩⟩, ⟨.polynomial 64, [27, 33, 31, 93, 16, 35, 69], ⟨357, true, (41821/200000)⟩⟩, ⟨.polynomial 23, [13, 47, 14, 46, 32, 80, 68], ⟨679, true, (22117/200000)⟩⟩, ⟨.polynomial 91, [29, 79, 27, 88, 18, 83, 68], ⟨268, true, (31267/200000)⟩⟩]
def state39 : List Endpoint := [⟨268, true, (31267/200000)⟩, ⟨679, true, (22117/200000)⟩, ⟨357, true, (41821/200000)⟩, ⟨29, true, (6559/62500)⟩, ⟨46, true, (5889/50000)⟩, ⟨147, true, (90117/500000)⟩, ⟨78, true, (19341/100000)⟩, ⟨267, true, (39071/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨268, true, (31267/200000)⟩, ⟨679, true, (22117/200000)⟩, ⟨357, true, (41821/200000)⟩, ⟨29, true, (6559/62500)⟩, ⟨46, true, (5889/50000)⟩, ⟨147, true, (90117/500000)⟩, ⟨78, true, (19341/100000)⟩, ⟨267, true, (39071/250000)⟩, ⟨27, true, (145729/1000000)⟩, ⟨247, true, (107987/500000)⟩, ⟨137, true, (69127/500000)⟩, ⟨39, true, (41109/125000)⟩, ⟨37, true, (229027/1000000)⟩, ⟨378, true, (159879/1000000)⟩, ⟨149, true, (112671/1000000)⟩, ⟨139, true, (5079/40000)⟩, ⟨13, true, (267861/1000000)⟩, ⟨236, true, (204003/1000000)⟩, ⟨36, true, (210711/1000000)⟩, ⟨124, true, (308371/500000)⟩, ⟨234, true, (384901/1000000)⟩, ⟨14, true, (223067/500000)⟩, ⟨34, true, (207719/500000)⟩, ⟨349, true, (721023/1000000)⟩, ⟨134, true, (352441/500000)⟩, ⟨579, true, (44327/250000)⟩, ⟨479, true, (228141/1000000)⟩, ⟨457, true, (65401/500000)⟩, ⟨127, true, (28633/125000)⟩, ⟨17, true, (87989/500000)⟩, ⟨26, true, (161793/1000000)⟩, ⟨367, true, (146761/1000000)⟩, ⟨179, true, (19273/200000)⟩, ⟨123, true, (75863/200000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 21, 22, 29, 30, 32, 33, 34, 35, 36, 37, 38, 43, 44, 47, 49, 53, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 80, [22, 32, 21, 55, 16, 26, 37], ⟨79, true, (40683/250000)⟩⟩, ⟨.polynomial 26, [21, 33, 20, 56, 34, 27, 38], ⟨279, true, (206487/1000000)⟩⟩, ⟨.polynomial 88, [10, 69, 65], ⟨25, true, (331729/1000000)⟩⟩, ⟨.polynomial 27, [21, 7, 63], ⟨34, true, (421491/1000000)⟩⟩, ⟨.polynomial 28, [72, 33, 9], ⟨14, true, (112303/250000)⟩⟩, ⟨.polynomial 81, [11, 4, 51], ⟨89, true, (224571/500000)⟩⟩, ⟨.polynomial 29, [23, 70, 66], ⟨234, true, (390003/1000000)⟩⟩, ⟨.polynomial 69, [16, 35, 12], ⟨124, true, (78159/125000)⟩⟩]
def state40 : List Endpoint := [⟨124, true, (78159/125000)⟩, ⟨234, true, (390003/1000000)⟩, ⟨89, true, (224571/500000)⟩, ⟨14, true, (112303/250000)⟩, ⟨34, true, (421491/1000000)⟩, ⟨25, true, (331729/1000000)⟩, ⟨279, true, (206487/1000000)⟩, ⟨79, true, (40683/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 92, [72, 8, 59], ⟨248, true, (68467/200000)⟩⟩, ⟨.polynomial 70, [18, 7, 35], ⟨249, true, (325301/500000)⟩⟩, ⟨.polynomial 30, [73, 8, 35], ⟨259, true, (95359/200000)⟩⟩, ⟨.polynomial 31, [39, 18, 60], ⟨126, true, (119587/250000)⟩⟩, ⟨.polynomial 71, [14, 67, 37], ⟨359, true, (479413/1000000)⟩⟩, ⟨.polynomial 33, [23, 44, 62], ⟨136, true, (75603/200000)⟩⟩, ⟨.polynomial 34, [45, 69, 15], ⟨369, true, (175173/500000)⟩⟩, ⟨.polynomial 72, [28, 70, 61], ⟨389, true, (345879/1000000)⟩⟩]
def state41 : List Endpoint := [⟨389, true, (345879/1000000)⟩, ⟨369, true, (175173/500000)⟩, ⟨136, true, (75603/200000)⟩, ⟨359, true, (479413/1000000)⟩, ⟨126, true, (119587/250000)⟩, ⟨259, true, (95359/200000)⟩, ⟨249, true, (325301/500000)⟩, ⟨248, true, (68467/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 37, [9], ⟨123, true, (390003/1000000)⟩⟩, ⟨.polynomial 39, [41], ⟨145, false, (147559/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 20, 85, 30, 84, 33, 68], ⟨179, true, (24151/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [63, 24, 48, 87, 49, 83, 7], ⟨267, true, (157059/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 80, 84, 37, 28, 32, 88], ⟨67, true, (119597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [63, 81, 85, 38, 4, 58], ⟨136, false, (574523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [64, 82, 86, 39, 14, 46], ⟨146, true, (187433/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [65, 83, 87, 40, 13, 46], ⟨469, true, (193277/1000000)⟩⟩]
def state42 : List Endpoint := [⟨469, true, (193277/1000000)⟩, ⟨146, true, (187433/1000000)⟩, ⟨136, false, (574523/1000000)⟩, ⟨67, true, (119597/1000000)⟩, ⟨267, true, (157059/1000000)⟩, ⟨179, true, (24151/250000)⟩, ⟨145, false, (147559/500000)⟩, ⟨123, true, (390003/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 84, 88, 41, 87, 26, 51], ⟨567, true, (24209/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [67, 85, 89, 42, 14, 12, 77], ⟨569, true, (201531/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [64, 51, 24, 89, 19, 87, 49], ⟨347, true, (359731/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [65, 52, 25, 90, 44, 84, 12], ⟨367, true, (75461/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [66, 53, 26, 91, 92, 81, 4], ⟨467, true, (21077/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [66, 6, 15, 89, 22, 12], ⟨236, true, (209581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [66, 6, 15, 90, 26, 41], ⟨36, true, (215919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [67, 7, 16, 91, 67], ⟨369, false, (269637/500000)⟩⟩]
def state43 : List Endpoint := [⟨369, false, (269637/500000)⟩, ⟨36, true, (215919/1000000)⟩, ⟨236, true, (209581/1000000)⟩, ⟨467, true, (21077/200000)⟩, ⟨367, true, (75461/500000)⟩, ⟨347, true, (359731/1000000)⟩, ⟨569, true, (201531/1000000)⟩, ⟨567, true, (24209/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 58, 87, 5, 48, 27, 98], ⟨17, true, (3629/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 59, 88, 6, 16, 25, 95], ⟨127, true, (117519/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,8, false⟩, [70, 60, 89, 7, 93, 18], ⟨378, true, (20149/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [71, 61, 90, 8, 70, 17, 85], ⟨157, false, (159163/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [14, 85, 8, 46, 59, 50, 12], ⟨479, true, (14409/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 86, 9, 47, 24, 87, 11], ⟨579, true, (181667/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,5, false⟩, [6, 39, 93, 10, 99, 91, 90], ⟨457, true, (131141/1000000)⟩⟩, ⟨.polynomial 42, [10, 88], ⟨134, true, (141047/200000)⟩⟩]
def state44 : List Endpoint := [⟨134, true, (141047/200000)⟩, ⟨457, true, (131141/1000000)⟩, ⟨579, true, (181667/1000000)⟩, ⟨479, true, (14409/62500)⟩, ⟨157, false, (159163/500000)⟩, ⟨378, true, (20149/125000)⟩, ⟨127, true, (117519/500000)⟩, ⟨17, true, (3629/20000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨134, true, (141047/200000)⟩, ⟨457, true, (131141/1000000)⟩, ⟨579, true, (181667/1000000)⟩, ⟨479, true, (14409/62500)⟩, ⟨157, false, (159163/500000)⟩, ⟨378, true, (20149/125000)⟩, ⟨127, true, (117519/500000)⟩, ⟨17, true, (3629/20000)⟩, ⟨369, false, (269637/500000)⟩, ⟨36, true, (215919/1000000)⟩, ⟨236, true, (209581/1000000)⟩, ⟨467, true, (21077/200000)⟩, ⟨367, true, (75461/500000)⟩, ⟨347, true, (359731/1000000)⟩, ⟨567, true, (24209/200000)⟩, ⟨67, true, (119597/1000000)⟩, ⟨267, true, (157059/1000000)⟩, ⟨179, true, (24151/250000)⟩, ⟨123, true, (390003/1000000)⟩, ⟨248, true, (68467/200000)⟩, ⟨89, true, (224571/500000)⟩, ⟨25, true, (331729/1000000)⟩, ⟨279, true, (206487/1000000)⟩, ⟨79, true, (40683/250000)⟩, ⟨679, true, (22117/200000)⟩, ⟨357, true, (41821/200000)⟩, ⟨29, true, (6559/62500)⟩, ⟨46, true, (5889/50000)⟩, ⟨147, true, (90117/500000)⟩, ⟨27, true, (145729/1000000)⟩, ⟨247, true, (107987/500000)⟩, ⟨137, true, (69127/500000)⟩, ⟨39, true, (41109/125000)⟩, ⟨149, true, (112671/1000000)⟩, ⟨139, true, (5079/40000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535983/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 21, 23, 31, 34, 37, 38, 39, 41, 42, 43, 44, 45, 48, 49, 50, 51, 54, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 43, [11, 24], ⟨349, true, (36141/50000)⟩⟩, ⟨.polynomial 45, [10, 28, 62], ⟨34, true, (426699/1000000)⟩⟩, ⟨.polynomial 47, [71, 9, 30], ⟨14, true, (113671/250000)⟩⟩, ⟨.polynomial 73, [72, 26, 6], ⟨49, true, (121569/250000)⟩⟩, ⟨.polynomial 82, [19, 27, 28], ⟨69, true, (196457/500000)⟩⟩, ⟨.polynomial 48, [15, 70, 66], ⟨234, true, (395581/1000000)⟩⟩, ⟨.polynomial 74, [36, 12, 34], ⟨124, true, (315623/500000)⟩⟩, ⟨.polynomial 89, [37, 29, 10], ⟨249, true, (130601/200000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (130601/200000)⟩, ⟨124, true, (315623/500000)⟩, ⟨234, true, (395581/1000000)⟩, ⟨69, true, (196457/500000)⟩, ⟨49, true, (121569/250000)⟩, ⟨14, true, (113671/250000)⟩, ⟨34, true, (426699/1000000)⟩, ⟨349, true, (36141/50000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 49, [14, 24, 58], ⟨126, true, (485097/1000000)⟩⟩, ⟨.polynomial 75, [34, 65, 11], ⟨359, true, (120943/250000)⟩⟩, ⟨.polynomial 51, [41, 22, 60], ⟨136, true, (11943/31250)⟩⟩, ⟨.polynomial 83, [23, 67, 35], ⟨369, true, (354507/1000000)⟩⟩, ⟨.polynomial 76, [17, 68, 59], ⟨389, true, (43399/125000)⟩⟩, ⟨.polynomial 52, [24, 65, 62], ⟨478, true, (58277/200000)⟩⟩, ⟨.polynomial 84, [12, 2, 46, 75, 51], ⟨36, true, (5507/25000)⟩⟩, ⟨.polynomial 53, [9, 4, 33, 76, 53], ⟨236, true, (42773/200000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (42773/200000)⟩, ⟨36, true, (5507/25000)⟩, ⟨478, true, (58277/200000)⟩, ⟨389, true, (43399/125000)⟩, ⟨369, true, (354507/1000000)⟩, ⟨136, true, (11943/31250)⟩, ⟨359, true, (120943/250000)⟩, ⟨126, true, (485097/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 54, [10, 47, 34, 29, 54], ⟨237, true, (111231/500000)⟩⟩, ⟨.polynomial 55, [11, 51, 35, 16, 55], ⟨239, true, (378931/1000000)⟩⟩, ⟨.polynomial 5, [11, 79, 83, 18, 61], ⟨146, true, (7533/40000)⟩⟩, ⟨.polynomial 8, [90, 19, 16, 37, 60], ⟨13, true, (277143/1000000)⟩⟩, ⟨.polynomial 9, [0, 53, 87, 20, 65], ⟨139, true, (128571/1000000)⟩⟩, ⟨.polynomial 57, [21, 72, 0, 76, 57], ⟨149, true, (11299/100000)⟩⟩, ⟨.polynomial 60, [16, 29, 22, 51, 40, 91, 63], ⟨37, true, (15033/62500)⟩⟩, ⟨.polynomial 93, [74, 0, 2, 91, 13, 30, 59], ⟨79, true, (169357/1000000)⟩⟩]
def state47 : List Endpoint := [⟨79, true, (169357/1000000)⟩, ⟨37, true, (15033/62500)⟩, ⟨149, true, (11299/100000)⟩, ⟨139, true, (128571/1000000)⟩, ⟨13, true, (277143/1000000)⟩, ⟨146, true, (7533/40000)⟩, ⟨239, true, (378931/1000000)⟩, ⟨237, true, (111231/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 90, [18, 91, 24, 50, 42, 20, 65], ⟨39, true, (5356/15625)⟩⟩, ⟨.polynomial 85, [42, 19, 81, 18, 4, 55, 65], ⟨137, true, (71129/500000)⟩⟩, ⟨.polynomial 94, [73, 20, 13, 56, 82, 45, 66], ⟨378, true, (81923/500000)⟩⟩, ⟨.polynomial 61, [89, 18, 82, 11, 86, 92, 65], ⟨256, true, (120709/500000)⟩⟩, ⟨.polynomial 62, [90, 34, 83, 11, 28, 92, 64], ⟨247, true, (27503/125000)⟩⟩, ⟨.polynomial 17, [77, 27, 49, 90, 24, 89, 66], ⟨68, true, (142927/1000000)⟩⟩, ⟨.polynomial 86, [51, 4, 94, 10, 98, 48, 66], ⟨27, true, (30301/200000)⟩⟩, ⟨.polynomial 63, [3, 5, 45, 49, 95, 20, 67], ⟨267, true, (40601/250000)⟩⟩]
def state48 : List Endpoint := [⟨267, true, (40601/250000)⟩, ⟨27, true, (30301/200000)⟩, ⟨68, true, (142927/1000000)⟩, ⟨247, true, (27503/125000)⟩, ⟨256, true, (120709/500000)⟩, ⟨378, true, (81923/500000)⟩, ⟨137, true, (71129/500000)⟩, ⟨39, true, (5356/15625)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 95, [3, 19, 18, 14, 51, 88, 69], ⟨278, true, (66211/250000)⟩⟩, ⟨.polynomial 19, [14, 89, 83, 32, 44, 12, 41], ⟨147, true, (11391/62500)⟩⟩, ⟨.polynomial 21, [106, 88, 104, 99, 55, 95, 76], ⟨46, true, (23731/200000)⟩⟩, ⟨.polynomial 87, [106, 37, 98, 103, 102, 99, 39], ⟨29, true, (21483/200000)⟩⟩, ⟨.polynomial 64, [30, 38, 35, 100, 18, 37, 76], ⟨357, true, (10769/50000)⟩⟩, ⟨.polynomial 23, [15, 49, 16, 48, 36, 87, 75], ⟨679, true, (13951/125000)⟩⟩, ⟨.polynomial 91, [32, 86, 30, 95, 20, 90, 75], ⟨268, true, (40203/250000)⟩⟩, ⟨.polynomial 26, [33, 56, 32, 95, 57, 42, 77], ⟨279, true, (213159/1000000)⟩⟩]
def state49 : List Endpoint := [⟨279, true, (213159/1000000)⟩, ⟨268, true, (40203/250000)⟩, ⟨679, true, (13951/125000)⟩, ⟨357, true, (10769/50000)⟩, ⟨29, true, (21483/200000)⟩, ⟨46, true, (23731/200000)⟩, ⟨147, true, (11391/62500)⟩, ⟨278, true, (66211/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨279, true, (213159/1000000)⟩, ⟨268, true, (40203/250000)⟩, ⟨679, true, (13951/125000)⟩, ⟨357, true, (10769/50000)⟩, ⟨29, true, (21483/200000)⟩, ⟨46, true, (23731/200000)⟩, ⟨147, true, (11391/62500)⟩, ⟨278, true, (66211/250000)⟩, ⟨267, true, (40601/250000)⟩, ⟨27, true, (30301/200000)⟩, ⟨68, true, (142927/1000000)⟩, ⟨247, true, (27503/125000)⟩, ⟨378, true, (81923/500000)⟩, ⟨137, true, (71129/500000)⟩, ⟨39, true, (5356/15625)⟩, ⟨79, true, (169357/1000000)⟩, ⟨37, true, (15033/62500)⟩, ⟨149, true, (11299/100000)⟩, ⟨139, true, (128571/1000000)⟩, ⟨13, true, (277143/1000000)⟩, ⟨236, true, (42773/200000)⟩, ⟨36, true, (5507/25000)⟩, ⟨349, true, (36141/50000)⟩, ⟨134, true, (141047/200000)⟩, ⟨457, true, (131141/1000000)⟩, ⟨579, true, (181667/1000000)⟩, ⟨479, true, (14409/62500)⟩, ⟨127, true, (117519/500000)⟩, ⟨17, true, (3629/20000)⟩, ⟨367, true, (75461/500000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 39, 40, 41, 42, 43, 46, 47, 52, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 88, [9, 62, 58], ⟨25, true, (67501/200000)⟩⟩, ⟨.polynomial 27, [22, 6, 56], ⟨34, true, (86387/200000)⟩⟩, ⟨.polynomial 96, [18, 64, 5], ⟨35, true, (137227/250000)⟩⟩, ⟨.polynomial 28, [66, 31, 9], ⟨14, true, (228353/500000)⟩⟩, ⟨.polynomial 68, [9, 14, 51], ⟨48, true, (177291/500000)⟩⟩, ⟨.polynomial 29, [25, 64, 60], ⟨234, true, (79973/200000)⟩⟩, ⟨.polynomial 69, [17, 33, 12], ⟨124, true, (318659/500000)⟩⟩, ⟨.polynomial 92, [66, 8, 54], ⟨248, true, (86703/250000)⟩⟩]
def state50 : List Endpoint := [⟨248, true, (86703/250000)⟩, ⟨124, true, (318659/500000)⟩, ⟨234, true, (79973/200000)⟩, ⟨48, true, (177291/500000)⟩, ⟨14, true, (228353/500000)⟩, ⟨35, true, (137227/250000)⟩, ⟨34, true, (86387/200000)⟩, ⟨25, true, (67501/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 70, [19, 8, 34], ⟨249, true, (663727/1000000)⟩⟩, ⟨.polynomial 30, [67, 9, 34], ⟨259, true, (243913/500000)⟩⟩, ⟨.polynomial 97, [18, 10, 12], ⟨269, true, (487171/1000000)⟩⟩, ⟨.polynomial 98, [18, 11, 53], ⟨289, true, (571003/1000000)⟩⟩, ⟨.polynomial 71, [15, 63, 37], ⟨359, true, (490047/1000000)⟩⟩, ⟨.polynomial 33, [26, 42, 58], ⟨136, true, (19309/50000)⟩⟩, ⟨.polynomial 34, [43, 65, 16], ⟨369, true, (35553/100000)⟩⟩, ⟨.polynomial 72, [27, 66, 57], ⟨389, true, (174923/500000)⟩⟩]
def state51 : List Endpoint := [⟨389, true, (174923/500000)⟩, ⟨369, true, (35553/100000)⟩, ⟨136, true, (19309/50000)⟩, ⟨359, true, (490047/1000000)⟩, ⟨289, true, (571003/1000000)⟩, ⟨269, true, (487171/1000000)⟩, ⟨259, true, (243913/500000)⟩, ⟨249, true, (663727/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 37, [10], ⟨123, true, (79973/200000)⟩⟩, ⟨.polynomial 39, [40], ⟨145, false, (58953/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 21, 80, 34, 79, 36, 64], ⟨179, true, (48387/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [57, 74, 78, 39, 2, 52], ⟨136, false, (573133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [58, 75, 79, 40, 13, 43], ⟨146, true, (9459/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [59, 76, 80, 41, 12, 43], ⟨469, true, (9769/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 77, 81, 42, 80, 25, 46], ⟨567, true, (30651/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [61, 78, 82, 43, 13, 10, 71], ⟨569, true, (204583/1000000)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (204583/1000000)⟩, ⟨567, true, (30651/250000)⟩, ⟨469, true, (9769/50000)⟩, ⟨146, true, (9459/50000)⟩, ⟨136, false, (573133/1000000)⟩, ⟨179, true, (48387/500000)⟩, ⟨145, false, (58953/200000)⟩, ⟨123, true, (79973/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [58, 49, 24, 82, 18, 80, 46], ⟨347, true, (14519/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [59, 50, 25, 83, 45, 77, 10], ⟨367, true, (19323/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [60, 51, 26, 84, 85, 75, 4], ⟨467, true, (26411/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [60, 6, 13, 82, 21, 10], ⟨236, true, (109303/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [60, 6, 13, 83, 26, 42], ⟨36, true, (224631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [61, 7, 14, 84, 61], ⟨369, false, (537171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 56, 81, 5, 49, 26, 91], ⟨17, true, (46349/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [63, 57, 82, 6, 14, 24, 88], ⟨127, true, (240013/1000000)⟩⟩]
def state53 : List Endpoint := [⟨127, true, (240013/1000000)⟩, ⟨17, true, (46349/250000)⟩, ⟨369, false, (537171/1000000)⟩, ⟨36, true, (224631/1000000)⟩, ⟨236, true, (109303/500000)⟩, ⟨467, true, (26411/250000)⟩, ⟨367, true, (19323/125000)⟩, ⟨347, true, (14519/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,8, false⟩, [64, 58, 83, 7, 86, 16], ⟨378, true, (32859/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [65, 59, 84, 8, 64, 15, 79], ⟨157, false, (19693/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [14, 79, 8, 47, 56, 51, 12], ⟨479, true, (116197/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 80, 9, 48, 22, 81, 11], ⟨579, true, (185123/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,5, false⟩, [6, 38, 87, 10, 92, 85, 84], ⟨457, true, (26329/200000)⟩⟩, ⟨.polynomial 42, [10, 82], ⟨134, true, (352747/500000)⟩⟩, ⟨.polynomial 43, [11, 40], ⟨349, true, (362051/500000)⟩⟩, ⟨.polynomial 45, [10, 44, 94], ⟨34, true, (218143/500000)⟩⟩]
def state54 : List Endpoint := [⟨34, true, (218143/500000)⟩, ⟨349, true, (362051/500000)⟩, ⟨134, true, (352747/500000)⟩, ⟨457, true, (26329/200000)⟩, ⟨579, true, (185123/1000000)⟩, ⟨479, true, (116197/500000)⟩, ⟨157, false, (19693/62500)⟩, ⟨378, true, (32859/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨34, true, (218143/500000)⟩, ⟨349, true, (362051/500000)⟩, ⟨134, true, (352747/500000)⟩, ⟨457, true, (26329/200000)⟩, ⟨579, true, (185123/1000000)⟩, ⟨479, true, (116197/500000)⟩, ⟨157, false, (19693/62500)⟩, ⟨378, true, (32859/200000)⟩, ⟨127, true, (240013/1000000)⟩, ⟨17, true, (46349/250000)⟩, ⟨369, false, (537171/1000000)⟩, ⟨236, true, (109303/500000)⟩, ⟨467, true, (26411/250000)⟩, ⟨367, true, (19323/125000)⟩, ⟨347, true, (14519/40000)⟩, ⟨567, true, (30651/250000)⟩, ⟨179, true, (48387/500000)⟩, ⟨123, true, (79973/200000)⟩, ⟨289, true, (571003/1000000)⟩, ⟨269, true, (487171/1000000)⟩, ⟨248, true, (86703/250000)⟩, ⟨48, true, (177291/500000)⟩, ⟨35, true, (137227/250000)⟩, ⟨25, true, (67501/200000)⟩, ⟨679, true, (13951/125000)⟩, ⟨357, true, (10769/50000)⟩, ⟨29, true, (21483/200000)⟩, ⟨147, true, (11391/62500)⟩, ⟨267, true, (40601/250000)⟩, ⟨27, true, (30301/200000)⟩, ⟨247, true, (27503/125000)⟩, ⟨137, true, (71129/500000)⟩, ⟨39, true, (5356/15625)⟩, ⟨79, true, (169357/1000000)⟩, ⟨149, true, (11299/100000)⟩, ⟨139, true, (128571/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535983/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 21, 23, 28, 29, 32, 35, 37, 39, 42, 43, 44, 46, 48, 49, 51, 53, 54, 55, 57, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 47, [68, 9, 27], ⟨14, true, (115163/250000)⟩⟩, ⟨.polynomial 73, [69, 34, 6], ⟨49, true, (494751/1000000)⟩⟩, ⟨.polynomial 48, [13, 66, 63], ⟨234, true, (202303/500000)⟩⟩, ⟨.polynomial 74, [33, 11, 30], ⟨124, true, (642293/1000000)⟩⟩, ⟨.polynomial 49, [12, 32, 55], ⟨126, true, (495417/1000000)⟩⟩, ⟨.polynomial 75, [30, 62, 9], ⟨359, true, (493503/1000000)⟩⟩, ⟨.polynomial 51, [37, 19, 57], ⟨136, true, (194921/500000)⟩⟩, ⟨.polynomial 83, [20, 64, 31], ⟨369, true, (44899/125000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (44899/125000)⟩, ⟨136, true, (194921/500000)⟩, ⟨359, true, (493503/1000000)⟩, ⟨126, true, (495417/1000000)⟩, ⟨124, true, (642293/1000000)⟩, ⟨234, true, (202303/500000)⟩, ⟨49, true, (494751/1000000)⟩, ⟨14, true, (115163/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 76, [15, 65, 56], ⟨389, true, (70059/200000)⟩⟩, ⟨.polynomial 52, [21, 62, 59], ⟨478, true, (72911/250000)⟩⟩, ⟨.polynomial 84, [10, 2, 42, 71, 48], ⟨36, true, (5711/25000)⟩⟩, ⟨.polynomial 53, [8, 4, 28, 72, 50], ⟨236, true, (44477/200000)⟩⟩, ⟨.polynomial 54, [9, 43, 29, 26, 51], ⟨237, true, (231261/1000000)⟩⟩, ⟨.polynomial 55, [10, 48, 30, 14, 52], ⟨239, true, (389693/1000000)⟩⟩, ⟨.polynomial 5, [10, 75, 78, 16, 58], ⟨146, true, (94959/500000)⟩⟩, ⟨.polynomial 8, [84, 17, 14, 32, 57], ⟨13, true, (285009/1000000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (285009/1000000)⟩, ⟨146, true, (94959/500000)⟩, ⟨239, true, (389693/1000000)⟩, ⟨237, true, (231261/1000000)⟩, ⟨236, true, (44477/200000)⟩, ⟨36, true, (5711/25000)⟩, ⟨478, true, (72911/250000)⟩, ⟨389, true, (70059/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 99, [85, 50, 82, 12, 62], ⟨129, true, (93283/1000000)⟩⟩, ⟨.polynomial 9, [1, 51, 83, 19, 63], ⟨139, true, (129901/1000000)⟩⟩, ⟨.polynomial 57, [20, 70, 0, 74, 55], ⟨149, true, (113251/1000000)⟩⟩, ⟨.polynomial 60, [16, 28, 21, 48, 36, 87, 61], ⟨37, true, (62489/250000)⟩⟩, ⟨.polynomial 93, [72, 0, 2, 87, 14, 29, 57], ⟨79, true, (87947/500000)⟩⟩, ⟨.polynomial 90, [18, 87, 23, 47, 38, 19, 63], ⟨39, true, (355099/1000000)⟩⟩, ⟨.polynomial 100, [15, 52, 73, 19, 53, 86, 64], ⟨367, true, (31177/200000)⟩⟩, ⟨.polynomial 85, [39, 20, 80, 19, 5, 53, 64], ⟨137, true, (145431/1000000)⟩⟩]
def state57 : List Endpoint := [⟨137, true, (145431/1000000)⟩, ⟨367, true, (31177/200000)⟩, ⟨39, true, (355099/1000000)⟩, ⟨79, true, (87947/500000)⟩, ⟨37, true, (62489/250000)⟩, ⟨149, true, (113251/1000000)⟩, ⟨139, true, (129901/1000000)⟩, ⟨129, true, (93283/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 94, [72, 21, 15, 54, 81, 44, 65], ⟨378, true, (83831/500000)⟩⟩, ⟨.polynomial 61, [87, 20, 81, 13, 84, 89, 64], ⟨256, true, (15369/62500)⟩⟩, ⟨.polynomial 62, [88, 34, 82, 13, 28, 89, 63], ⟨247, true, (22349/100000)⟩⟩, ⟨.polynomial 101, [76, 24, 45, 88, 46, 87, 65], ⟨268, true, (32957/200000)⟩⟩, ⟨.polynomial 86, [51, 4, 91, 12, 95, 45, 65], ⟨27, true, (156417/1000000)⟩⟩, ⟨.polynomial 63, [3, 5, 44, 46, 92, 22, 66], ⟨267, true, (167881/1000000)⟩⟩, ⟨.polynomial 78, [98, 21, 20, 8, 51, 87, 68], ⟨78, true, (51213/250000)⟩⟩, ⟨.polynomial 95, [4, 22, 21, 17, 51, 88, 69], ⟨278, true, (271567/1000000)⟩⟩]
def state58 : List Endpoint := [⟨278, true, (271567/1000000)⟩, ⟨78, true, (51213/250000)⟩, ⟨267, true, (167881/1000000)⟩, ⟨27, true, (156417/1000000)⟩, ⟨268, true, (32957/200000)⟩, ⟨247, true, (22349/100000)⟩, ⟨256, true, (15369/62500)⟩, ⟨378, true, (83831/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨278, true, (271567/1000000)⟩, ⟨78, true, (51213/250000)⟩, ⟨267, true, (167881/1000000)⟩, ⟨27, true, (156417/1000000)⟩, ⟨268, true, (32957/200000)⟩, ⟨247, true, (22349/100000)⟩, ⟨378, true, (83831/500000)⟩, ⟨137, true, (145431/1000000)⟩, ⟨367, true, (31177/200000)⟩, ⟨39, true, (355099/1000000)⟩, ⟨79, true, (87947/500000)⟩, ⟨37, true, (62489/250000)⟩, ⟨149, true, (113251/1000000)⟩, ⟨139, true, (129901/1000000)⟩, ⟨129, true, (93283/1000000)⟩, ⟨13, true, (285009/1000000)⟩, ⟨146, true, (94959/500000)⟩, ⟨239, true, (389693/1000000)⟩, ⟨236, true, (44477/200000)⟩, ⟨36, true, (5711/25000)⟩, ⟨124, true, (642293/1000000)⟩, ⟨234, true, (202303/500000)⟩, ⟨349, true, (362051/500000)⟩, ⟨134, true, (352747/500000)⟩, ⟨457, true, (26329/200000)⟩, ⟨579, true, (185123/1000000)⟩, ⟨479, true, (116197/500000)⟩, ⟨157, false, (19693/62500)⟩, ⟨127, true, (240013/1000000)⟩, ⟨17, true, (46349/250000)⟩, ⟨369, false, (537171/1000000)⟩, ⟨467, true, (26411/250000)⟩, ⟨179, true, (48387/500000)⟩, ⟨123, true, (79973/200000)⟩, ⟨35, true, (137227/250000)⟩, ⟨25, true, (67501/200000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 28, 29, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 48, 49, 54, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 19, [16, 57, 51, 22, 31, 13, 30], ⟨147, true, (18379/100000)⟩⟩, ⟨.polynomial 21, [70, 56, 35, 64, 36, 61, 44], ⟨46, true, (24193/200000)⟩⟩, ⟨.polynomial 87, [70, 27, 16, 68, 67, 64, 29], ⟨29, true, (54811/500000)⟩⟩, ⟨.polynomial 64, [24, 28, 25, 65, 20, 27, 44], ⟨357, true, (13801/62500)⟩⟩, ⟨.polynomial 23, [16, 12, 17, 35, 26, 55, 43], ⟨679, true, (112629/1000000)⟩⟩, ⟨.polynomial 26, [26, 37, 25, 62, 38, 31, 44], ⟨279, true, (218843/1000000)⟩⟩, ⟨.polynomial 88, [9, 72, 68], ⟨25, true, (342417/1000000)⟩⟩, ⟨.polynomial 27, [26, 5, 67], ⟨34, true, (88481/200000)⟩⟩]
def state59 : List Endpoint := [⟨34, true, (88481/200000)⟩, ⟨25, true, (342417/1000000)⟩, ⟨279, true, (218843/1000000)⟩, ⟨679, true, (112629/1000000)⟩, ⟨357, true, (13801/62500)⟩, ⟨29, true, (54811/500000)⟩, ⟨46, true, (24193/200000)⟩, ⟨147, true, (18379/100000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 96, [19, 74, 4], ⟨35, true, (140943/250000)⟩⟩, ⟨.polynomial 28, [76, 38, 8], ⟨14, true, (231093/500000)⟩⟩, ⟨.polynomial 81, [11, 20, 58], ⟨89, true, (236873/500000)⟩⟩, ⟨.polynomial 29, [29, 74, 71], ⟨234, true, (81677/200000)⟩⟩, ⟨.polynomial 69, [17, 40, 11], ⟨124, true, (647293/1000000)⟩⟩, ⟨.polynomial 92, [76, 17, 66], ⟨248, true, (70157/200000)⟩⟩, ⟨.polynomial 70, [19, 8, 40], ⟨249, true, (674727/1000000)⟩⟩, ⟨.polynomial 30, [77, 9, 40], ⟨259, true, (248483/500000)⟩⟩]
def state60 : List Endpoint := [⟨259, true, (248483/500000)⟩, ⟨249, true, (674727/1000000)⟩, ⟨248, true, (70157/200000)⟩, ⟨124, true, (647293/1000000)⟩, ⟨234, true, (81677/200000)⟩, ⟨89, true, (236873/500000)⟩, ⟨14, true, (231093/500000)⟩, ⟨35, true, (140943/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 97, [18, 10, 11], ⟨269, true, (499353/1000000)⟩⟩, ⟨.polynomial 98, [17, 11, 65], ⟨289, true, (58341/100000)⟩⟩, ⟨.polynomial 71, [14, 75, 43], ⟨359, true, (498939/1000000)⟩⟩, ⟨.polynomial 33, [26, 27, 70], ⟨136, true, (98579/250000)⟩⟩, ⟨.polynomial 34, [28, 77, 15], ⟨369, true, (180757/500000)⟩⟩, ⟨.polynomial 72, [27, 78, 69], ⟨389, true, (176831/500000)⟩⟩, ⟨.polynomial 37, [10], ⟨123, true, (81677/200000)⟩⟩, ⟨.polynomial 39, [46], ⟨145, false, (147253/500000)⟩⟩]
def state61 : List Endpoint := [⟨145, false, (147253/500000)⟩, ⟨123, true, (81677/200000)⟩, ⟨389, true, (176831/500000)⟩, ⟨369, true, (180757/500000)⟩, ⟨136, true, (98579/250000)⟩, ⟨359, true, (498939/1000000)⟩, ⟨289, true, (58341/100000)⟩, ⟨269, true, (499353/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 20, 90, 35, 89, 37, 76], ⟨179, true, (19383/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [69, 85, 88, 43, 28, 36, 92], ⟨67, true, (124053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [70, 86, 89, 44, 3, 65], ⟨136, false, (571933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [71, 87, 90, 45, 14, 50], ⟨146, true, (190623/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [72, 88, 91, 46, 13, 50], ⟨469, true, (19711/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [73, 89, 92, 47, 91, 25, 53], ⟨567, true, (1938/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [74, 90, 93, 48, 14, 11, 84], ⟨569, true, (51781/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [71, 56, 25, 93, 19, 92, 53], ⟨347, true, (365783/1000000)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (365783/1000000)⟩, ⟨569, true, (51781/250000)⟩, ⟨567, true, (1938/15625)⟩, ⟨469, true, (19711/100000)⟩, ⟨146, true, (190623/1000000)⟩, ⟨136, false, (571933/1000000)⟩, ⟨67, true, (124053/1000000)⟩, ⟨179, true, (19383/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [72, 57, 26, 94, 50, 90, 11], ⟨367, true, (157973/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [73, 58, 27, 95, 96, 88, 4], ⟨467, true, (52929/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [73, 6, 14, 94, 22, 11], ⟨236, true, (45411/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [73, 6, 14, 95, 27, 44], ⟨36, true, (116867/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [74, 7, 15, 96, 74], ⟨369, false, (535441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [75, 63, 94, 5, 52, 27, 102], ⟨17, true, (1179/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [76, 64, 95, 6, 15, 25, 52], ⟨127, true, (48879/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [77, 65, 96, 7, 76, 15, 91], ⟨157, false, (31229/100000)⟩⟩]
def state63 : List Endpoint := [⟨157, false, (31229/100000)⟩, ⟨127, true, (48879/200000)⟩, ⟨17, true, (1179/6250)⟩, ⟨369, false, (535441/1000000)⟩, ⟨36, true, (116867/500000)⟩, ⟨236, true, (45411/200000)⟩, ⟨467, true, (52929/500000)⟩, ⟨367, true, (157973/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨157, false, (31229/100000)⟩, ⟨127, true, (48879/200000)⟩, ⟨17, true, (1179/6250)⟩, ⟨369, false, (535441/1000000)⟩, ⟨36, true, (116867/500000)⟩, ⟨236, true, (45411/200000)⟩, ⟨467, true, (52929/500000)⟩, ⟨367, true, (157973/1000000)⟩, ⟨347, true, (365783/1000000)⟩, ⟨569, true, (51781/250000)⟩, ⟨567, true, (1938/15625)⟩, ⟨469, true, (19711/100000)⟩, ⟨136, false, (571933/1000000)⟩, ⟨67, true, (124053/1000000)⟩, ⟨179, true, (19383/200000)⟩, ⟨123, true, (81677/200000)⟩, ⟨389, true, (176831/500000)⟩, ⟨359, true, (498939/1000000)⟩, ⟨289, true, (58341/100000)⟩, ⟨269, true, (499353/1000000)⟩, ⟨248, true, (70157/200000)⟩, ⟨89, true, (236873/500000)⟩, ⟨35, true, (140943/250000)⟩, ⟨25, true, (342417/1000000)⟩, ⟨279, true, (218843/1000000)⟩, ⟨679, true, (112629/1000000)⟩, ⟨357, true, (13801/62500)⟩, ⟨29, true, (54811/500000)⟩, ⟨46, true, (24193/200000)⟩, ⟨147, true, (18379/100000)⟩, ⟨27, true, (156417/1000000)⟩, ⟨247, true, (22349/100000)⟩, ⟨137, true, (145431/1000000)⟩, ⟨79, true, (87947/500000)⟩, ⟨149, true, (113251/1000000)⟩, ⟨139, true, (129901/1000000)⟩, ⟨349, true, (362051/500000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 21, 22, 23, 26, 29, 31, 33, 34, 35, 36, 37, 38, 39, 43, 45, 47, 50, 52, 53, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [12, 52, 7, 32, 38, 59], ⟨357, false, (396777/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [13, 53, 8, 33, 37, 35, 12], ⟨479, true, (116951/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 54, 9, 34, 19, 55, 11], ⟨579, true, (188027/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,5, false⟩, [6, 28, 61, 10, 65, 59, 58], ⟨457, true, (33031/250000)⟩⟩, ⟨.polynomial 42, [10, 56], ⟨134, true, (176427/250000)⟩⟩, ⟨.polynomial 43, [11, 30], ⟨349, true, (725337/1000000)⟩⟩, ⟨.polynomial 45, [10, 34, 67], ⟨34, true, (447699/1000000)⟩⟩, ⟨.polynomial 47, [75, 9, 36], ⟨14, true, (46543/100000)⟩⟩]
def state64 : List Endpoint := [⟨14, true, (46543/100000)⟩, ⟨34, true, (447699/1000000)⟩, ⟨349, true, (725337/1000000)⟩, ⟨134, true, (176427/250000)⟩, ⟨457, true, (33031/250000)⟩, ⟨579, true, (188027/1000000)⟩, ⟨479, true, (116951/500000)⟩, ⟨357, false, (396777/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 73, [76, 41, 6], ⟨49, true, (125699/250000)⟩⟩, ⟨.polynomial 82, [22, 42, 34], ⟨69, true, (12893/31250)⟩⟩, ⟨.polynomial 48, [15, 74, 71], ⟨234, true, (82611/200000)⟩⟩, ⟨.polynomial 74, [42, 12, 40], ⟨124, true, (26067/40000)⟩⟩, ⟨.polynomial 102, [75, 36, 9], ⟨259, true, (49987/100000)⟩⟩, ⟨.polynomial 75, [39, 71, 10], ⟨359, true, (501843/1000000)⟩⟩, ⟨.polynomial 51, [46, 21, 66], ⟨136, true, (99101/250000)⟩⟩, ⟨.polynomial 52, [21, 69, 66], ⟨478, true, (145929/500000)⟩⟩]
def state65 : List Endpoint := [⟨478, true, (145929/500000)⟩, ⟨136, true, (99101/250000)⟩, ⟨359, true, (501843/1000000)⟩, ⟨259, true, (49987/100000)⟩, ⟨124, true, (26067/40000)⟩, ⟨234, true, (82611/200000)⟩, ⟨69, true, (12893/31250)⟩, ⟨49, true, (125699/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 53, [5, 1, 31, 77, 56], ⟨236, true, (11507/50000)⟩⟩, ⟨.polynomial 54, [6, 49, 32, 25, 57], ⟨237, true, (59741/250000)⟩⟩, ⟨.polynomial 55, [7, 53, 33, 12, 58], ⟨239, true, (399173/1000000)⟩⟩, ⟨.polynomial 5, [7, 80, 83, 14, 64], ⟨146, true, (19127/100000)⟩⟩, ⟨.polynomial 8, [89, 15, 12, 35, 63], ⟨13, true, (36467/125000)⟩⟩, ⟨.polynomial 99, [90, 55, 87, 9, 68], ⟨129, true, (47237/500000)⟩⟩, ⟨.polynomial 9, [1, 56, 88, 17, 69], ⟨139, true, (65519/500000)⟩⟩, ⟨.polynomial 57, [18, 76, 0, 80, 61], ⟨149, true, (56737/500000)⟩⟩]
def state66 : List Endpoint := [⟨149, true, (56737/500000)⟩, ⟨139, true, (65519/500000)⟩, ⟨129, true, (47237/500000)⟩, ⟨13, true, (36467/125000)⟩, ⟨146, true, (19127/100000)⟩, ⟨239, true, (399173/1000000)⟩, ⟨237, true, (59741/250000)⟩, ⟨236, true, (11507/50000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 60, [13, 26, 19, 54, 39, 92, 67], ⟨37, true, (32271/125000)⟩⟩, ⟨.polynomial 93, [78, 0, 2, 92, 11, 27, 63], ⟨79, true, (181503/1000000)⟩⟩, ⟨.polynomial 90, [15, 92, 21, 53, 41, 17, 69], ⟨39, true, (91589/250000)⟩⟩, ⟨.polynomial 100, [12, 58, 79, 16, 59, 91, 70], ⟨367, true, (160333/1000000)⟩⟩, ⟨.polynomial 85, [42, 17, 86, 16, 5, 59, 70], ⟨137, true, (148229/1000000)⟩⟩, ⟨.polynomial 94, [78, 18, 45, 60, 87, 49, 71], ⟨378, true, (21403/125000)⟩⟩, ⟨.polynomial 103, [92, 49, 85, 13, 16, 94, 69], ⟨256, true, (125609/500000)⟩⟩, ⟨.polynomial 62, [93, 32, 88, 13, 26, 94, 69], ⟨247, true, (226533/1000000)⟩⟩]
def state67 : List Endpoint := [⟨247, true, (226533/1000000)⟩, ⟨256, true, (125609/500000)⟩, ⟨378, true, (21403/125000)⟩, ⟨137, true, (148229/1000000)⟩, ⟨367, true, (160333/1000000)⟩, ⟨39, true, (91589/250000)⟩, ⟨79, true, (181503/1000000)⟩, ⟨37, true, (32271/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 17, [82, 25, 53, 93, 22, 92, 71], ⟨68, true, (3757/25000)⟩⟩, ⟨.polynomial 101, [83, 22, 51, 94, 52, 93, 72], ⟨268, true, (168507/1000000)⟩⟩, ⟨.polynomial 86, [57, 5, 97, 13, 101, 49, 72], ⟨27, true, (160703/1000000)⟩⟩, ⟨.polynomial 63, [4, 6, 45, 50, 98, 20, 73], ⟨267, true, (21629/125000)⟩⟩, ⟨.polynomial 95, [4, 52, 20, 17, 56, 94, 75], ⟨278, true, (138841/500000)⟩⟩, ⟨.polynomial 19, [17, 95, 89, 31, 43, 14, 40], ⟨147, true, (18511/100000)⟩⟩, ⟨.polynomial 21, [108, 94, 60, 102, 61, 99, 82], ⟨46, true, (123407/1000000)⟩⟩, ⟨.polynomial 104, [81, 77, 28, 92, 20, 96, 33], ⟨125, false, (30013/40000)⟩⟩]
def state68 : List Endpoint := [⟨125, false, (30013/40000)⟩, ⟨46, true, (123407/1000000)⟩, ⟨147, true, (18511/100000)⟩, ⟨278, true, (138841/500000)⟩, ⟨267, true, (21629/125000)⟩, ⟨27, true, (160703/1000000)⟩, ⟨268, true, (168507/1000000)⟩, ⟨68, true, (3757/25000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨125, false, (30013/40000)⟩, ⟨46, true, (123407/1000000)⟩, ⟨147, true, (18511/100000)⟩, ⟨278, true, (138841/500000)⟩, ⟨267, true, (21629/125000)⟩, ⟨27, true, (160703/1000000)⟩, ⟨268, true, (168507/1000000)⟩, ⟨68, true, (3757/25000)⟩, ⟨247, true, (226533/1000000)⟩, ⟨256, true, (125609/500000)⟩, ⟨378, true, (21403/125000)⟩, ⟨137, true, (148229/1000000)⟩, ⟨367, true, (160333/1000000)⟩, ⟨39, true, (91589/250000)⟩, ⟨79, true, (181503/1000000)⟩, ⟨37, true, (32271/125000)⟩, ⟨149, true, (56737/500000)⟩, ⟨139, true, (65519/500000)⟩, ⟨129, true, (47237/500000)⟩, ⟨13, true, (36467/125000)⟩, ⟨239, true, (399173/1000000)⟩, ⟨236, true, (11507/50000)⟩, ⟨259, true, (49987/100000)⟩, ⟨124, true, (26067/40000)⟩, ⟨234, true, (82611/200000)⟩, ⟨34, true, (447699/1000000)⟩, ⟨349, true, (725337/1000000)⟩, ⟨134, true, (176427/250000)⟩, ⟨457, true, (33031/250000)⟩, ⟨579, true, (188027/1000000)⟩, ⟨479, true, (116951/500000)⟩, ⟨357, false, (396777/1000000)⟩, ⟨157, false, (31229/100000)⟩, ⟨127, true, (48879/200000)⟩, ⟨17, true, (1179/6250)⟩, ⟨467, true, (52929/500000)⟩, ⟨569, true, (51781/250000)⟩, ⟨179, true, (19383/200000)⟩, ⟨123, true, (81677/200000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 46, 49, 54, 55, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 105, [72, 28, 24, 69, 25, 65, 31], ⟨24, true, (232719/1000000)⟩⟩, ⟨.polynomial 87, [72, 30, 19, 70, 69, 66, 33], ⟨29, true, (6989/62500)⟩⟩, ⟨.polynomial 64, [26, 31, 28, 67, 22, 30, 46], ⟨357, true, (112871/500000)⟩⟩, ⟨.polynomial 106, [12, 40, 39, 36, 25, 57, 42], ⟨157, true, (165113/1000000)⟩⟩, ⟨.polynomial 23, [20, 16, 21, 39, 30, 58, 46], ⟨679, true, (14193/125000)⟩⟩, ⟨.polynomial 26, [29, 42, 28, 65, 43, 35, 47], ⟨279, true, (223799/1000000)⟩⟩, ⟨.polynomial 88, [11, 75, 71], ⟨25, true, (346703/1000000)⟩⟩, ⟨.polynomial 96, [22, 76, 4], ⟨35, true, (57691/100000)⟩⟩]
def state69 : List Endpoint := [⟨35, true, (57691/100000)⟩, ⟨25, true, (346703/1000000)⟩, ⟨279, true, (223799/1000000)⟩, ⟨679, true, (14193/125000)⟩, ⟨157, true, (165113/1000000)⟩, ⟨357, true, (112871/500000)⟩, ⟨29, true, (6989/62500)⟩, ⟨24, true, (232719/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 28, [78, 42, 10], ⟨14, true, (1867/4000)⟩⟩, ⟨.polynomial 68, [10, 16, 65], ⟨48, true, (366687/1000000)⟩⟩, ⟨.polynomial 29, [31, 76, 73], ⟨234, true, (20807/50000)⟩⟩, ⟨.polynomial 69, [19, 44, 13], ⟨124, true, (328019/500000)⟩⟩, ⟨.polynomial 92, [78, 18, 68], ⟨248, true, (354507/1000000)⟩⟩, ⟨.polynomial 70, [21, 7, 43], ⟨249, true, (342117/500000)⟩⟩, ⟨.polynomial 30, [79, 8, 43], ⟨259, true, (252413/500000)⟩⟩, ⟨.polynomial 97, [19, 9, 10], ⟨269, true, (4083/8000)⟩⟩]
def state70 : List Endpoint := [⟨269, true, (4083/8000)⟩, ⟨259, true, (252413/500000)⟩, ⟨249, true, (342117/500000)⟩, ⟨248, true, (354507/1000000)⟩, ⟨124, true, (328019/500000)⟩, ⟨234, true, (20807/50000)⟩, ⟨48, true, (366687/1000000)⟩, ⟨14, true, (1867/4000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 98, [19, 10, 67], ⟨289, true, (594481/1000000)⟩⟩, ⟨.polynomial 71, [14, 77, 46], ⟨359, true, (506769/1000000)⟩⟩, ⟨.polynomial 33, [29, 30, 72], ⟨136, true, (200781/500000)⟩⟩, ⟨.polynomial 34, [31, 79, 14], ⟨369, true, (366877/1000000)⟩⟩, ⟨.polynomial 72, [30, 80, 71], ⟨389, true, (44653/125000)⟩⟩, ⟨.polynomial 37, [10], ⟨123, true, (20807/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 19, 91, 37, 90, 39, 77], ⟨179, true, (24259/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [70, 86, 89, 44, 1, 65], ⟨136, false, (14271/25000)⟩⟩]
def state71 : List Endpoint := [⟨136, false, (14271/25000)⟩, ⟨179, true, (24259/250000)⟩, ⟨123, true, (20807/50000)⟩, ⟨389, true, (44653/125000)⟩, ⟨369, true, (366877/1000000)⟩, ⟨136, true, (200781/500000)⟩, ⟨359, true, (506769/1000000)⟩, ⟨289, true, (594481/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [71, 87, 90, 45, 12, 51], ⟨146, true, (38377/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [72, 88, 91, 46, 11, 51], ⟨469, true, (6207/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [73, 89, 92, 47, 91, 23, 54], ⟨567, true, (125347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [74, 90, 93, 48, 12, 9, 84], ⟨569, true, (41867/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [28, 24, 61, 93, 49, 89, 9], ⟨367, true, (161423/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [72, 58, 23, 94, 18, 93, 55], ⟨347, true, (368371/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [73, 59, 24, 95, 96, 88, 4], ⟨467, true, (21209/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [73, 6, 12, 94, 20, 9], ⟨236, true, (234807/1000000)⟩⟩]
def state72 : List Endpoint := [⟨236, true, (234807/1000000)⟩, ⟨467, true, (21209/200000)⟩, ⟨347, true, (368371/1000000)⟩, ⟨367, true, (161423/1000000)⟩, ⟨569, true, (41867/200000)⟩, ⟨567, true, (125347/1000000)⟩, ⟨469, true, (6207/31250)⟩, ⟨146, true, (38377/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [73, 6, 12, 95, 73], ⟨369, false, (533927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [74, 63, 93, 3, 52, 24, 101], ⟨17, true, (191411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [75, 64, 94, 4, 12, 22, 52], ⟨127, true, (31109/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [11, 89, 6, 46, 61, 51, 9], ⟨479, true, (58817/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 90, 7, 47, 18, 91, 8], ⟨579, true, (95309/500000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,5, false⟩, [4, 32, 97, 8, 101, 95, 94], ⟨457, true, (66277/500000)⟩⟩, ⟨.polynomial 42, [7, 92], ⟨134, true, (141179/200000)⟩⟩, ⟨.polynomial 43, [8, 34], ⟨349, true, (726439/1000000)⟩⟩]
def state73 : List Endpoint := [⟨349, true, (726439/1000000)⟩, ⟨134, true, (141179/200000)⟩, ⟨457, true, (66277/500000)⟩, ⟨579, true, (95309/500000)⟩, ⟨479, true, (58817/250000)⟩, ⟨127, true, (31109/125000)⟩, ⟨17, true, (191411/1000000)⟩, ⟨369, false, (533927/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨349, true, (726439/1000000)⟩, ⟨134, true, (141179/200000)⟩, ⟨457, true, (66277/500000)⟩, ⟨579, true, (95309/500000)⟩, ⟨479, true, (58817/250000)⟩, ⟨127, true, (31109/125000)⟩, ⟨17, true, (191411/1000000)⟩, ⟨369, false, (533927/1000000)⟩, ⟨236, true, (234807/1000000)⟩, ⟨467, true, (21209/200000)⟩, ⟨347, true, (368371/1000000)⟩, ⟨367, true, (161423/1000000)⟩, ⟨569, true, (41867/200000)⟩, ⟨567, true, (125347/1000000)⟩, ⟨179, true, (24259/250000)⟩, ⟨123, true, (20807/50000)⟩, ⟨389, true, (44653/125000)⟩, ⟨289, true, (594481/1000000)⟩, ⟨269, true, (4083/8000)⟩, ⟨248, true, (354507/1000000)⟩, ⟨48, true, (366687/1000000)⟩, ⟨35, true, (57691/100000)⟩, ⟨25, true, (346703/1000000)⟩, ⟨279, true, (223799/1000000)⟩, ⟨679, true, (14193/125000)⟩, ⟨157, true, (165113/1000000)⟩, ⟨357, true, (112871/500000)⟩, ⟨29, true, (6989/62500)⟩, ⟨24, true, (232719/1000000)⟩, ⟨147, true, (18511/100000)⟩, ⟨27, true, (160703/1000000)⟩, ⟨247, true, (226533/1000000)⟩, ⟨137, true, (148229/1000000)⟩, ⟨39, true, (91589/250000)⟩, ⟨79, true, (181503/1000000)⟩, ⟨149, true, (56737/500000)⟩, ⟨139, true, (65519/500000)⟩, ⟨239, true, (399173/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (52010516277/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 23, 24, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 42, 45, 48, 51, 53, 54, 56, 57, 60, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 47, [69, 6, 29], ⟨14, true, (469521/1000000)⟩⟩, ⟨.polynomial 73, [70, 35, 5], ⟨49, true, (509771/1000000)⟩⟩, ⟨.polynomial 48, [10, 67, 64], ⟨234, true, (420807/1000000)⟩⟩, ⟨.polynomial 74, [34, 8, 32], ⟨124, true, (132103/200000)⟩⟩, ⟨.polynomial 107, [68, 9, 29], ⟨125, true, (101397/200000)⟩⟩, ⟨.polynomial 102, [69, 28, 8], ⟨259, true, (507417/1000000)⟩⟩, ⟨.polynomial 75, [32, 65, 9], ⟨359, true, (6367/12500)⟩⟩, ⟨.polynomial 51, [39, 18, 60], ⟨136, true, (100663/250000)⟩⟩]
def state74 : List Endpoint := [⟨136, true, (100663/250000)⟩, ⟨359, true, (6367/12500)⟩, ⟨259, true, (507417/1000000)⟩, ⟨125, true, (101397/200000)⟩, ⟨124, true, (132103/200000)⟩, ⟨234, true, (420807/1000000)⟩, ⟨49, true, (509771/1000000)⟩, ⟨14, true, (469521/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 83, [19, 67, 32], ⟨369, true, (367967/1000000)⟩⟩, ⟨.polynomial 52, [18, 64, 61], ⟨478, true, (58409/200000)⟩⟩, ⟨.polynomial 108, [7, 3, 47, 73, 50], ⟨235, true, (197269/500000)⟩⟩, ⟨.polynomial 53, [8, 3, 26, 73, 52], ⟨236, true, (59367/250000)⟩⟩, ⟨.polynomial 54, [9, 44, 27, 22, 53], ⟨237, true, (246059/1000000)⟩⟩, ⟨.polynomial 55, [10, 49, 28, 13, 54], ⟨239, true, (6372/15625)⟩⟩, ⟨.polynomial 5, [10, 76, 79, 15, 60], ⟨146, true, (96271/500000)⟩⟩, ⟨.polynomial 8, [85, 16, 14, 30, 59], ⟨13, true, (37227/125000)⟩⟩]
def state75 : List Endpoint := [⟨13, true, (37227/125000)⟩, ⟨146, true, (96271/500000)⟩, ⟨239, true, (6372/15625)⟩, ⟨237, true, (246059/1000000)⟩, ⟨236, true, (59367/250000)⟩, ⟨235, true, (197269/500000)⟩, ⟨478, true, (58409/200000)⟩, ⟨369, true, (367967/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 99, [86, 51, 83, 12, 64], ⟨129, true, (95593/1000000)⟩⟩, ⟨.polynomial 9, [1, 52, 84, 18, 65], ⟨139, true, (132063/1000000)⟩⟩, ⟨.polynomial 57, [19, 72, 0, 76, 57], ⟨149, true, (113673/1000000)⟩⟩, ⟨.polynomial 109, [52, 0, 86, 19, 66], ⟨139, true, (132279/1000000)⟩⟩, ⟨.polynomial 60, [17, 26, 21, 50, 35, 89, 64], ⟨37, true, (10619/40000)⟩⟩, ⟨.polynomial 93, [75, 0, 1, 89, 14, 27, 60], ⟨79, true, (18653/100000)⟩⟩, ⟨.polynomial 90, [19, 89, 23, 49, 37, 20, 66], ⟨39, true, (11773/31250)⟩⟩, ⟨.polynomial 100, [15, 54, 76, 20, 55, 88, 67], ⟨367, true, (41111/250000)⟩⟩]
def state76 : List Endpoint := [⟨367, true, (41111/250000)⟩, ⟨39, true, (11773/31250)⟩, ⟨79, true, (18653/100000)⟩, ⟨37, true, (10619/40000)⟩, ⟨139, true, (132279/1000000)⟩, ⟨149, true, (113673/1000000)⟩, ⟨139, true, (132063/1000000)⟩, ⟨129, true, (95593/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 85, [38, 21, 83, 20, 4, 55, 67], ⟨137, true, (75429/500000)⟩⟩, ⟨.polynomial 94, [75, 22, 41, 56, 84, 44, 68], ⟨378, true, (17459/100000)⟩⟩, ⟨.polynomial 103, [89, 44, 82, 14, 19, 91, 66], ⟨256, true, (32077/125000)⟩⟩, ⟨.polynomial 62, [90, 32, 85, 14, 28, 91, 66], ⟨247, true, (45901/200000)⟩⟩, ⟨.polynomial 101, [79, 25, 45, 90, 46, 89, 68], ⟨268, true, (171869/1000000)⟩⟩, ⟨.polynomial 86, [51, 4, 93, 13, 97, 44, 68], ⟨27, true, (164633/1000000)⟩⟩, ⟨.polynomial 63, [3, 5, 43, 45, 94, 22, 69], ⟨267, true, (22247/125000)⟩⟩, ⟨.polynomial 110, [59, 22, 29, 19, 58, 93, 74], ⟨36, true, (61919/250000)⟩⟩]
def state77 : List Endpoint := [⟨36, true, (61919/250000)⟩, ⟨267, true, (22247/125000)⟩, ⟨27, true, (164633/1000000)⟩, ⟨268, true, (171869/1000000)⟩, ⟨247, true, (45901/200000)⟩, ⟨256, true, (32077/125000)⟩, ⟨378, true, (17459/100000)⟩, ⟨137, true, (75429/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 78, [101, 48, 22, 9, 52, 91, 72], ⟨78, true, (214823/1000000)⟩⟩, ⟨.polynomial 95, [5, 49, 23, 19, 52, 92, 73], ⟨278, true, (28351/100000)⟩⟩, ⟨.polynomial 19, [19, 93, 87, 34, 43, 14, 41], ⟨147, true, (186341/1000000)⟩⟩, ⟨.polynomial 21, [106, 92, 56, 100, 57, 97, 80], ⟨46, true, (125559/1000000)⟩⟩, ⟨.polynomial 104, [79, 75, 33, 90, 22, 94, 36], ⟨125, false, (373363/500000)⟩⟩, ⟨.polynomial 64, [34, 40, 37, 101, 23, 39, 80], ⟨357, true, (57567/250000)⟩⟩, ⟨.polynomial 106, [11, 52, 50, 43, 32, 91, 76], ⟨157, true, (168829/1000000)⟩⟩, ⟨.polynomial 23, [20, 15, 19, 48, 39, 92, 80], ⟨679, true, (114409/1000000)⟩⟩]
def state78 : List Endpoint := [⟨679, true, (114409/1000000)⟩, ⟨157, true, (168829/1000000)⟩, ⟨357, true, (57567/250000)⟩, ⟨125, false, (373363/500000)⟩, ⟨46, true, (125559/1000000)⟩, ⟨147, true, (186341/1000000)⟩, ⟨278, true, (28351/100000)⟩, ⟨78, true, (214823/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨679, true, (114409/1000000)⟩, ⟨157, true, (168829/1000000)⟩, ⟨357, true, (57567/250000)⟩, ⟨125, false, (373363/500000)⟩, ⟨46, true, (125559/1000000)⟩, ⟨147, true, (186341/1000000)⟩, ⟨278, true, (28351/100000)⟩, ⟨78, true, (214823/1000000)⟩, ⟨36, true, (61919/250000)⟩, ⟨267, true, (22247/125000)⟩, ⟨27, true, (164633/1000000)⟩, ⟨268, true, (171869/1000000)⟩, ⟨247, true, (45901/200000)⟩, ⟨378, true, (17459/100000)⟩, ⟨137, true, (75429/500000)⟩, ⟨367, true, (41111/250000)⟩, ⟨39, true, (11773/31250)⟩, ⟨79, true, (18653/100000)⟩, ⟨37, true, (10619/40000)⟩, ⟨139, true, (132279/1000000)⟩, ⟨149, true, (113673/1000000)⟩, ⟨129, true, (95593/1000000)⟩, ⟨13, true, (37227/125000)⟩, ⟨239, true, (6372/15625)⟩, ⟨236, true, (59367/250000)⟩, ⟨235, true, (197269/500000)⟩, ⟨125, true, (101397/200000)⟩, ⟨349, true, (726439/1000000)⟩, ⟨134, true, (141179/200000)⟩, ⟨457, true, (66277/500000)⟩, ⟨579, true, (95309/500000)⟩, ⟨479, true, (58817/250000)⟩, ⟨127, true, (31109/125000)⟩, ⟨17, true, (191411/1000000)⟩, ⟨179, true, (24259/250000)⟩, ⟨123, true, (20807/50000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 35, 40, 41, 42, 43, 44, 45, 46, 54, 55, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 111, [25, 34, 26, 55, 35, 30, 36], ⟨279, true, (7141/31250)⟩⟩, ⟨.polynomial 88, [11, 65, 61], ⟨25, true, (350633/1000000)⟩⟩, ⟨.polynomial 27, [10, 6, 60], ⟨34, true, (93247/200000)⟩⟩, ⟨.polynomial 96, [21, 67, 5], ⟨35, true, (588743/1000000)⟩⟩, ⟨.polynomial 28, [69, 37, 9], ⟨14, true, (14711/31250)⟩⟩, ⟨.polynomial 81, [12, 22, 51], ⟨89, true, (494353/1000000)⟩⟩, ⟨.polynomial 29, [30, 67, 64], ⟨234, true, (105867/250000)⟩⟩, ⟨.polynomial 69, [19, 39, 12], ⟨124, true, (332359/500000)⟩⟩]
def state79 : List Endpoint := [⟨124, true, (332359/500000)⟩, ⟨234, true, (105867/250000)⟩, ⟨89, true, (494353/1000000)⟩, ⟨14, true, (14711/31250)⟩, ⟨35, true, (588743/1000000)⟩, ⟨34, true, (93247/200000)⟩, ⟨25, true, (350633/1000000)⟩, ⟨279, true, (7141/31250)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 92, [69, 19, 59], ⟨248, true, (357869/1000000)⟩⟩, ⟨.polynomial 70, [21, 8, 40], ⟨249, true, (138657/200000)⟩⟩, ⟨.polynomial 30, [70, 9, 40], ⟨259, true, (51213/100000)⟩⟩, ⟨.polynomial 97, [20, 10, 11], ⟨269, true, (520897/1000000)⟩⟩, ⟨.polynomial 98, [18, 11, 58], ⟨289, true, (302511/500000)⟩⟩, ⟨.polynomial 71, [15, 68, 43], ⟨359, true, (256943/500000)⟩⟩, ⟨.polynomial 33, [28, 29, 63], ⟨136, true, (204151/500000)⟩⟩, ⟨.polynomial 34, [30, 70, 15], ⟨369, true, (371853/1000000)⟩⟩]
def state80 : List Endpoint := [⟨369, true, (371853/1000000)⟩, ⟨136, true, (204151/500000)⟩, ⟨359, true, (256943/500000)⟩, ⟨289, true, (302511/500000)⟩, ⟨269, true, (520897/1000000)⟩, ⟨259, true, (51213/100000)⟩, ⟨249, true, (138657/200000)⟩, ⟨248, true, (357869/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 72, [29, 71, 62], ⟨389, true, (36059/100000)⟩⟩, ⟨.polynomial 37, [10], ⟨123, true, (105867/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 20, 82, 36, 81, 37, 68], ⟨179, true, (97167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 77, 80, 43, 29, 37, 84], ⟨67, true, (127397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [63, 78, 81, 44, 2, 58], ⟨136, false, (569807/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [64, 79, 82, 45, 13, 49], ⟨146, true, (96567/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [65, 80, 83, 46, 12, 49], ⟨469, true, (40011/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 81, 84, 47, 83, 25, 52], ⟨567, true, (63287/500000)⟩⟩]
def state81 : List Endpoint := [⟨567, true, (63287/500000)⟩, ⟨469, true, (40011/200000)⟩, ⟨146, true, (96567/500000)⟩, ⟨136, false, (569807/1000000)⟩, ⟨67, true, (127397/1000000)⟩, ⟨179, true, (97167/1000000)⟩, ⟨123, true, (105867/250000)⟩, ⟨389, true, (36059/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [67, 82, 85, 48, 13, 10, 76], ⟨569, true, (211367/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [28, 26, 57, 85, 49, 81, 10], ⟨367, true, (164931/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [65, 56, 25, 86, 19, 85, 53], ⟨347, true, (185417/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [66, 57, 26, 87, 88, 80, 4], ⟨467, true, (53111/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [66, 6, 13, 86, 21, 10], ⟨236, true, (121099/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [66, 6, 13, 87, 26, 45], ⟨36, true, (126223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [67, 7, 14, 88, 67], ⟨369, false, (33281/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 62, 86, 4, 53, 26, 94], ⟨17, true, (193923/1000000)⟩⟩]
def state82 : List Endpoint := [⟨17, true, (193923/1000000)⟩, ⟨369, false, (33281/62500)⟩, ⟨36, true, (126223/500000)⟩, ⟨236, true, (121099/500000)⟩, ⟨467, true, (53111/500000)⟩, ⟨347, true, (185417/500000)⟩, ⟨367, true, (164931/1000000)⟩, ⟨569, true, (211367/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 63, 87, 5, 14, 24, 53], ⟨127, true, (31643/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [12, 82, 7, 47, 60, 53, 10], ⟨479, true, (118277/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 83, 8, 48, 20, 84, 9], ⟨579, true, (24129/125000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 4,5, false⟩, [4, 35, 90, 9, 94, 88, 87], ⟨457, true, (66481/500000)⟩⟩, ⟨.polynomial 43, [8, 36], ⟨349, true, (727481/1000000)⟩⟩, ⟨.polynomial 45, [7, 41, 95], ⟨34, true, (94201/200000)⟩⟩, ⟨.polynomial 47, [103, 6, 43], ⟨14, true, (29579/62500)⟩⟩, ⟨.polynomial 112, [7, 19, 88], ⟨16, true, (5179/12500)⟩⟩]
def state83 : List Endpoint := [⟨16, true, (5179/12500)⟩, ⟨14, true, (29579/62500)⟩, ⟨34, true, (94201/200000)⟩, ⟨349, true, (727481/1000000)⟩, ⟨457, true, (66481/500000)⟩, ⟨579, true, (24129/125000)⟩, ⟨479, true, (118277/500000)⟩, ⟨127, true, (31643/125000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨16, true, (5179/12500)⟩, ⟨14, true, (29579/62500)⟩, ⟨34, true, (94201/200000)⟩, ⟨349, true, (727481/1000000)⟩, ⟨457, true, (66481/500000)⟩, ⟨579, true, (24129/125000)⟩, ⟨479, true, (118277/500000)⟩, ⟨127, true, (31643/125000)⟩, ⟨17, true, (193923/1000000)⟩, ⟨369, false, (33281/62500)⟩, ⟨236, true, (121099/500000)⟩, ⟨467, true, (53111/500000)⟩, ⟨347, true, (185417/500000)⟩, ⟨367, true, (164931/1000000)⟩, ⟨567, true, (63287/500000)⟩, ⟨67, true, (127397/1000000)⟩, ⟨179, true, (97167/1000000)⟩, ⟨123, true, (105867/250000)⟩, ⟨389, true, (36059/100000)⟩, ⟨289, true, (302511/500000)⟩, ⟨269, true, (520897/1000000)⟩, ⟨248, true, (357869/1000000)⟩, ⟨89, true, (494353/1000000)⟩, ⟨35, true, (588743/1000000)⟩, ⟨25, true, (350633/1000000)⟩, ⟨279, true, (7141/31250)⟩, ⟨679, true, (114409/1000000)⟩, ⟨157, true, (168829/1000000)⟩, ⟨357, true, (57567/250000)⟩, ⟨147, true, (186341/1000000)⟩, ⟨27, true, (164633/1000000)⟩, ⟨247, true, (45901/200000)⟩, ⟨137, true, (75429/500000)⟩, ⟨79, true, (18653/100000)⟩, ⟨139, true, (132279/1000000)⟩, ⟨149, true, (113673/1000000)⟩, ⟨239, true, (6372/15625)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 20, 21, 22, 23, 27, 28, 31, 34, 36, 38, 39, 40, 41, 42, 45, 50, 52, 54, 57, 59, 60, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 82, [15, 33, 26], ⟨69, true, (26771/62500)⟩⟩, ⟨.polynomial 48, [11, 62, 59], ⟨234, true, (214099/500000)⟩⟩, ⟨.polynomial 74, [33, 9, 31], ⟨124, true, (66899/100000)⟩⟩, ⟨.polynomial 89, [34, 28, 9], ⟨249, true, (694571/1000000)⟩⟩, ⟨.polynomial 107, [64, 11, 31], ⟨125, true, (514973/1000000)⟩⟩, ⟨.polynomial 113, [17, 37, 34], ⟨134, true, (708033/1000000)⟩⟩, ⟨.polynomial 75, [34, 61, 11], ⟨359, true, (5163/10000)⟩⟩, ⟨.polynomial 51, [39, 20, 56], ⟨136, true, (408789/1000000)⟩⟩]
def state84 : List Endpoint := [⟨136, true, (408789/1000000)⟩, ⟨359, true, (5163/10000)⟩, ⟨134, true, (708033/1000000)⟩, ⟨125, true, (514973/1000000)⟩, ⟨249, true, (694571/1000000)⟩, ⟨124, true, (66899/100000)⟩, ⟨234, true, (214099/500000)⟩, ⟨69, true, (26771/62500)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 52, [19, 59, 56], ⟨478, true, (146111/500000)⟩⟩, ⟨.polynomial 108, [7, 2, 45, 68, 47], ⟨235, true, (25351/62500)⟩⟩, ⟨.polynomial 53, [8, 2, 27, 68, 49], ⟨236, true, (244639/1000000)⟩⟩, ⟨.polynomial 54, [9, 43, 28, 23, 50], ⟨237, true, (252863/1000000)⟩⟩, ⟨.polynomial 55, [10, 46, 29, 15, 51], ⟨239, true, (13003/31250)⟩⟩, ⟨.polynomial 114, [72, 31, 70, 6, 51], ⟨358, true, (7201/40000)⟩⟩, ⟨.polynomial 5, [11, 72, 75, 8, 58], ⟨146, true, (97019/500000)⟩⟩, ⟨.polynomial 7, [76, 18, 11, 73, 59], ⟨469, true, (200383/1000000)⟩⟩]
def state85 : List Endpoint := [⟨469, true, (200383/1000000)⟩, ⟨146, true, (97019/500000)⟩, ⟨358, true, (7201/40000)⟩, ⟨239, true, (13003/31250)⟩, ⟨237, true, (252863/1000000)⟩, ⟨236, true, (244639/1000000)⟩, ⟨235, true, (25351/62500)⟩, ⟨478, true, (146111/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 8, [82, 10, 17, 33, 58], ⟨13, true, (303777/1000000)⟩⟩, ⟨.polynomial 99, [83, 52, 80, 14, 62], ⟨129, true, (19333/200000)⟩⟩, ⟨.polynomial 9, [1, 53, 81, 12, 63], ⟨139, true, (66653/500000)⟩⟩, ⟨.polynomial 57, [13, 69, 0, 73, 56], ⟨149, true, (57081/500000)⟩⟩, ⟨.polynomial 115, [7, 0, 2, 23, 61], ⟨139, true, (67213/500000)⟩⟩, ⟨.polynomial 60, [19, 29, 15, 51, 38, 86, 63], ⟨37, true, (13633/50000)⟩⟩, ⟨.polynomial 93, [72, 0, 1, 86, 15, 30, 59], ⟨79, true, (1531/8000)⟩⟩, ⟨.polynomial 100, [15, 54, 72, 21, 55, 84, 65], ⟨367, true, (168479/1000000)⟩⟩]
def state86 : List Endpoint := [⟨367, true, (168479/1000000)⟩, ⟨79, true, (1531/8000)⟩, ⟨37, true, (13633/50000)⟩, ⟨139, true, (67213/500000)⟩, ⟨149, true, (57081/500000)⟩, ⟨139, true, (66653/500000)⟩, ⟨129, true, (19333/200000)⟩, ⟨13, true, (303777/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 85, [40, 22, 79, 21, 3, 55, 65], ⟨137, true, (153651/1000000)⟩⟩, ⟨.polynomial 103, [84, 45, 77, 14, 18, 86, 63], ⟨256, true, (261761/1000000)⟩⟩, ⟨.polynomial 62, [85, 33, 80, 14, 20, 86, 63], ⟨247, true, (232599/1000000)⟩⟩, ⟨.polynomial 17, [74, 29, 49, 85, 26, 84, 65], ⟨68, true, (78501/500000)⟩⟩, ⟨.polynomial 101, [75, 26, 47, 86, 48, 85, 66], ⟨268, true, (87537/500000)⟩⟩, ⟨.polynomial 63, [3, 4, 43, 46, 89, 21, 66], ⟨267, true, (182853/1000000)⟩⟩, ⟨.polynomial 95, [3, 48, 21, 17, 51, 85, 68], ⟨278, true, (289197/1000000)⟩⟩, ⟨.polynomial 19, [16, 86, 80, 34, 42, 10, 40], ⟨147, true, (187757/1000000)⟩⟩]
def state87 : List Endpoint := [⟨147, true, (187757/1000000)⟩, ⟨278, true, (289197/1000000)⟩, ⟨267, true, (182853/1000000)⟩, ⟨268, true, (87537/500000)⟩, ⟨68, true, (78501/500000)⟩, ⟨247, true, (232599/1000000)⟩, ⟨256, true, (261761/1000000)⟩, ⟨137, true, (153651/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨147, true, (187757/1000000)⟩, ⟨278, true, (289197/1000000)⟩, ⟨267, true, (182853/1000000)⟩, ⟨268, true, (87537/500000)⟩, ⟨68, true, (78501/500000)⟩, ⟨247, true, (232599/1000000)⟩, ⟨137, true, (153651/1000000)⟩, ⟨367, true, (168479/1000000)⟩, ⟨79, true, (1531/8000)⟩, ⟨139, true, (67213/500000)⟩, ⟨149, true, (57081/500000)⟩, ⟨13, true, (303777/1000000)⟩, ⟨469, true, (200383/1000000)⟩, ⟨358, true, (7201/40000)⟩, ⟨239, true, (13003/31250)⟩, ⟨236, true, (244639/1000000)⟩, ⟨235, true, (25351/62500)⟩, ⟨478, true, (146111/500000)⟩, ⟨125, true, (514973/1000000)⟩, ⟨234, true, (214099/500000)⟩, ⟨16, true, (5179/12500)⟩, ⟨349, true, (727481/1000000)⟩, ⟨457, true, (66481/500000)⟩, ⟨579, true, (24129/125000)⟩, ⟨479, true, (118277/500000)⟩, ⟨127, true, (31643/125000)⟩, ⟨17, true, (193923/1000000)⟩, ⟨467, true, (53111/500000)⟩, ⟨347, true, (185417/500000)⟩, ⟨179, true, (97167/1000000)⟩, ⟨123, true, (105867/250000)⟩, ⟨35, true, (588743/1000000)⟩, ⟨25, true, (350633/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (52010516277/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 15, 16, 18, 19, 21, 22, 23, 27, 30, 32, 35, 36, 37, 38, 39, 40, 43, 44, 48, 49, 55, 56, 69, 70, 71, 72, 73, 75, 76, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 21, [58, 46, 31, 53, 32, 50, 38], ⟨46, true, (63753/500000)⟩⟩, ⟨.polynomial 64, [20, 24, 22, 53, 15, 23, 38], ⟨357, true, (58653/250000)⟩⟩, ⟨.polynomial 23, [12, 9, 11, 29, 23, 44, 37], ⟨679, true, (3607/31250)⟩⟩, ⟨.polynomial 111, [19, 32, 21, 50, 33, 26, 36], ⟨279, true, (234463/1000000)⟩⟩, ⟨.polynomial 28, [60, 30, 4], ⟨14, true, (11867/25000)⟩⟩, ⟨.polynomial 68, [4, 9, 49], ⟨48, true, (94377/250000)⟩⟩, ⟨.polynomial 116, [62, 14, 30], ⟨49, true, (520929/1000000)⟩⟩, ⟨.polynomial 29, [22, 60, 57], ⟨234, true, (430639/1000000)⟩⟩]
def state88 : List Endpoint := [⟨234, true, (430639/1000000)⟩, ⟨49, true, (520929/1000000)⟩, ⟨48, true, (94377/250000)⟩, ⟨14, true, (11867/25000)⟩, ⟨279, true, (234463/1000000)⟩, ⟨679, true, (3607/31250)⟩, ⟨357, true, (58653/250000)⟩, ⟨46, true, (63753/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 69, [13, 33, 8], ⟨124, true, (1347/2000)⟩⟩, ⟨.polynomial 92, [62, 12, 53], ⟨248, true, (180537/500000)⟩⟩, ⟨.polynomial 70, [15, 6, 34], ⟨249, true, (10994/15625)⟩⟩, ⟨.polynomial 30, [63, 7, 34], ⟨259, true, (104099/200000)⟩⟩, ⟨.polynomial 31, [37, 14, 54], ⟨126, true, (528997/1000000)⟩⟩, ⟨.polynomial 98, [14, 9, 53], ⟨289, true, (30833/50000)⟩⟩, ⟨.polynomial 117, [42, 20, 14], ⟨134, true, (356121/500000)⟩⟩, ⟨.polynomial 71, [13, 62, 38], ⟨359, true, (130161/250000)⟩⟩]
def state89 : List Endpoint := [⟨359, true, (130161/250000)⟩, ⟨134, true, (356121/500000)⟩, ⟨289, true, (30833/50000)⟩, ⟨126, true, (528997/1000000)⟩, ⟨259, true, (104099/200000)⟩, ⟨249, true, (10994/15625)⟩, ⟨248, true, (180537/500000)⟩, ⟨124, true, (1347/2000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 33, [22, 23, 58], ⟨136, true, (41513/100000)⟩⟩, ⟨.polynomial 34, [24, 64, 14], ⟨369, true, (376903/1000000)⟩⟩, ⟨.polynomial 118, [62, 30, 59], ⟨489, true, (386383/1000000)⟩⟩, ⟨.polynomial 37, [11], ⟨123, true, (430639/1000000)⟩⟩, ⟨.polynomial 39, [5], ⟨145, false, (143879/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 71, 74, 36, 1, 56], ⟨136, false, (568797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [61, 72, 75, 37, 13, 7], ⟨146, true, (97633/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [62, 73, 76, 38, 12, 44], ⟨469, true, (201657/1000000)⟩⟩]
def state90 : List Endpoint := [⟨469, true, (201657/1000000)⟩, ⟨146, true, (97633/500000)⟩, ⟨136, false, (568797/1000000)⟩, ⟨145, false, (143879/500000)⟩, ⟨123, true, (430639/1000000)⟩, ⟨489, true, (386383/1000000)⟩, ⟨369, true, (376903/1000000)⟩, ⟨136, true, (41513/100000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [63, 74, 77, 39, 12, 8, 69], ⟨569, true, (106749/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [61, 48, 21, 77, 17, 76, 46], ⟨347, true, (23329/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [62, 49, 22, 78, 79, 72, 2], ⟨467, true, (5321/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [62, 4, 10, 77, 19, 7], ⟨236, true, (124827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [63, 28, 34, 2, 20, 8], ⟨237, true, (258883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 53, 76, 3, 40, 24, 84], ⟨17, true, (196393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [64, 54, 77, 4, 63, 9, 73], ⟨157, false, (304153/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [9, 73, 38, 37, 15, 74, 6], ⟨579, true, (195471/1000000)⟩⟩]
def state91 : List Endpoint := [⟨579, true, (195471/1000000)⟩, ⟨157, false, (304153/1000000)⟩, ⟨17, true, (196393/1000000)⟩, ⟨237, true, (258883/1000000)⟩, ⟨236, true, (124827/500000)⟩, ⟨467, true, (5321/50000)⟩, ⟨347, true, (23329/62500)⟩, ⟨569, true, (106749/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-94377/250000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-520929/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-11867/25000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-430639/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-180537/500000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-30833/50000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-10994/15625),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-104099/200000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-7201/40000),[])]
def factor10 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor11 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-727481/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor13 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-386383/1000000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-124827/500000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-5179/12500),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-258883/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-195471/1000000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-196393/1000000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-23329/62500),[])]
def factor22 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-187757/1000000),[])]
def factor24 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-234463/1000000),[])]
def factor27 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-528997/1000000),[])]
def factor29 : Polynomial := [(1,[5]),(-1,[3])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] false
end CoordinateRelation35
def factor35 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[11]), (1,[3, 10]), (-1,[0, 10])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation37
def factor37 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor38 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-41513/100000),[])]
def factor44 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-146111/500000),[])]
def factor45 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((304153/1000000),[])]
def factor46 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-5321/50000),[])]
def factor47 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-63753/500000),[])]
def factor48 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor49 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor50 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-376903/1000000),[])]
def factor51 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (94377/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((94377/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (520929/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((520929/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (11867/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((11867/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (430639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((430639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (180537/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((180537/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (30833/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((30833/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (10994/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((10994/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (104099/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((104099/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨358, true, (7201/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((7201/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (727481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((727481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (386383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((386383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (124827/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((124827/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (5179/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((5179/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (258883/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((258883/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (195471/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((195471/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (196393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((196393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (23329/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((23329/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (187757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((187757/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (234463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((234463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (528997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((528997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,8,4,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation37.terms (by simpa [CoordinateRelation37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (41513/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((41513/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (146111/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((146111/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (304153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((304153/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (5321/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((5321/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (63753/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((63753/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (376903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((376903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((29441/200000),(134463/500000)), ((26641/200000),(218383/1000000)), ((174177/250000),(380949/500000)), ((187171/250000),(792321/1000000)), ((174177/250000),(29263/40000)), ((187171/250000),(845373/1000000)), ((197427/250000),(209663/250000)), ((414697/1000000),(107689/200000)), ((410261/1000000),(223963/500000)), ((141861/250000),(314251/500000)), ((876733/1000000),1), ((29441/200000),(33717/100000)), ((26641/200000),(161333/1000000)), ((918483/1000000),1)]

def box0 : Box := [((31/251),(80363/200000)), ((31/251),(15407/40000)), ((24593/40000),(220/251)), ((285953/500000),(220/251)), ((535983/1000000),(220/251)), ((119637/200000),(220/251)), ((628943/1000000),(220/251)), ((26729/125000),(161721/250000)), ((43301/200000),(594199/1000000)), ((1529/5000),(713673/1000000)), ((707437/1000000),1), ((31/251),(232271/500000)), ((31/251),(14003/25000)), ((707437/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(498987/1000000)⟩, ⟨1,0,false,(117763/250000)⟩, ⟨2,0,false,(80363/200000)⟩, ⟨2,5,true,(119637/200000)⟩, ⟨3,1,false,(15407/40000)⟩, ⟨3,2,true,(24593/40000)⟩, ⟨3,3,true,(285953/500000)⟩, ⟨4,11,false,(232271/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(80363/200000)), ((31/251),(15407/40000)), ((24593/40000),(220/251)), ((285953/500000),(220/251)), ((161/250),(800477/1000000)), ((119637/200000),(220/251)), ((628943/1000000),(220/251)), ((26729/125000),(161721/250000)), ((43301/200000),(594199/1000000)), ((1529/5000),(713673/1000000)), ((798453/1000000),1), ((31/251),(232271/500000)), ((31/251),(89/250)), ((771381/1000000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(148033/200000)⟩, ⟨6,12,false,(42579/100000)⟩, ⟨6,13,true,(771381/1000000)⟩, ⟨7,4,true,(161/250)⟩, ⟨7,12,false,(89/250)⟩, ⟨8,10,true,(193801/250000)⟩, ⟨9,10,true,(798453/1000000)⟩, ⟨10,4,false,(800477/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48531/125000)), ((31/251),(15407/40000)), ((24593/40000),(220/251)), ((174177/250000),(220/251)), ((161/250),(792321/1000000)), ((119637/200000),(860949/1000000)), ((628943/1000000),(220/251)), ((331551/1000000),(161721/250000)), ((43301/200000),(594199/1000000)), ((1529/5000),(713673/1000000)), ((798453/1000000),1), ((31/251),(232033/500000)), ((31/251),(44857/200000)), ((194549/250000),1)]
def cutGroup2 : List Cut := [⟨11,3,true,(174177/250000)⟩, ⟨11,12,false,(44857/200000)⟩, ⟨12,4,false,(792321/1000000)⟩, ⟨13,11,false,(232033/500000)⟩, ⟨14,5,false,(860949/1000000)⟩, ⟨14,13,true,(194549/250000)⟩, ⟨15,7,true,(331551/1000000)⟩, ⟨16,0,false,(48531/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48531/125000)), ((31/251),(15407/40000)), ((24593/40000),(220/251)), ((174177/250000),(220/251)), ((161/250),(792321/1000000)), ((119637/200000),(860949/1000000)), ((628943/1000000),(430771/500000)), ((331551/1000000),(161721/250000)), ((66579/250000),(550361/1000000)), ((184579/500000),(170437/250000)), ((798453/1000000),1), ((31/251),(232033/500000)), ((31/251),(44857/200000)), ((194549/250000),1)]
def cutGroup3 : List Cut := [⟨17,6,false,(430771/500000)⟩, ⟨18,9,true,(343807/1000000)⟩, ⟨19,9,false,(88467/125000)⟩, ⟨20,8,true,(66579/250000)⟩, ⟨21,8,false,(550361/1000000)⟩, ⟨22,9,false,(686833/1000000)⟩, ⟨23,9,false,(170437/250000)⟩, ⟨24,9,true,(184579/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(48531/125000)), ((31/251),(15407/40000)), ((161/250),(873889/1000000)), ((174177/250000),(860949/1000000)), ((161/250),(792321/1000000)), ((174177/250000),(860949/1000000)), ((358749/500000),(430771/500000)), ((331551/1000000),(157983/250000)), ((22373/62500),(550361/1000000)), ((184579/500000),(170437/250000)), ((798453/1000000),1), ((31/251),(232033/500000)), ((31/251),(44857/200000)), ((194549/250000),1)]
def cutGroup4 : List Cut := [⟨25,7,false,(157983/250000)⟩, ⟨26,8,true,(22373/62500)⟩, ⟨27,6,true,(358749/500000)⟩, ⟨28,5,true,(299761/500000)⟩, ⟨29,3,false,(860949/1000000)⟩, ⟨29,5,true,(174177/250000)⟩, ⟨30,2,true,(161/250)⟩, ⟨31,2,false,(873889/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(48531/125000)), ((126111/1000000),(15407/40000)), ((161/250),(380949/500000)), ((174177/250000),(792321/1000000)), ((174177/250000),(792321/1000000)), ((174177/250000),(860949/1000000)), ((358749/500000),(430771/500000)), ((331551/1000000),(157983/250000)), ((22373/62500),(550361/1000000)), ((184579/500000),(170437/250000)), ((869577/1000000),1), ((31/251),(206889/500000)), ((126111/1000000),(44857/200000)), ((194549/250000),1)]
def cutGroup5 : List Cut := [⟨32,12,true,(126111/1000000)⟩, ⟨33,1,true,(126111/1000000)⟩, ⟨34,3,false,(792321/1000000)⟩, ⟨34,4,true,(174177/250000)⟩, ⟨35,11,false,(458847/1000000)⟩, ⟨36,2,false,(380949/500000)⟩, ⟨36,10,true,(869577/1000000)⟩, ⟨36,11,false,(206889/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((5851/40000),(386269/1000000)), ((130129/1000000),(218383/1000000)), ((174177/250000),(380949/500000)), ((174177/250000),(792321/1000000)), ((174177/250000),(380949/500000)), ((174177/250000),(860949/1000000)), ((358749/500000),(430771/500000)), ((331551/1000000),(157983/250000)), ((22373/62500),(550361/1000000)), ((184579/500000),(170437/250000)), ((869577/1000000),1), ((29441/200000),(206889/500000)), ((130129/1000000),(44857/200000)), ((194549/250000),1)]
def cutGroup6 : List Cut := [⟨37,2,true,(174177/250000)⟩, ⟨37,4,false,(380949/500000)⟩, ⟨38,0,true,(5851/40000)⟩, ⟨39,1,true,(130129/1000000)⟩, ⟨2,0,false,(386269/1000000)⟩, ⟨40,12,true,(130129/1000000)⟩, ⟨41,11,true,(29441/200000)⟩, ⟨3,1,false,(218383/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((5851/40000),(386269/1000000)), ((130129/1000000),(218383/1000000)), ((174177/250000),(380949/500000)), ((187171/250000),(792321/1000000)), ((174177/250000),(29263/40000)), ((174177/250000),(860949/1000000)), ((358749/500000),(430771/500000)), ((331551/1000000),(157983/250000)), ((22373/62500),(550361/1000000)), ((184579/500000),(170437/250000)), ((876733/1000000),1), ((29441/200000),(23577/62500)), ((130129/1000000),(161333/1000000)), ((918483/1000000),1)]
def cutGroup7 : List Cut := [⟨4,11,false,(23577/62500)⟩, ⟨6,13,true,(808873/1000000)⟩, ⟨8,10,true,(870433/1000000)⟩, ⟨9,10,true,(876733/1000000)⟩, ⟨10,4,false,(29263/40000)⟩, ⟨11,3,true,(187171/250000)⟩, ⟨11,12,false,(161333/1000000)⟩, ⟨11,13,true,(918483/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((5851/40000),(22579/62500)), ((130129/1000000),(218383/1000000)), ((174177/250000),(380949/500000)), ((187171/250000),(792321/1000000)), ((174177/250000),(29263/40000)), ((174177/250000),(845373/1000000)), ((358749/500000),(209663/250000)), ((402757/1000000),(157983/250000)), ((22373/62500),(21881/40000)), ((204887/500000),(170437/250000)), ((876733/1000000),1), ((29441/200000),(23577/62500)), ((130129/1000000),(161333/1000000)), ((918483/1000000),1)]
def cutGroup8 : List Cut := [⟨14,5,false,(845373/1000000)⟩, ⟨15,7,true,(197583/500000)⟩, ⟨42,6,false,(5349/6250)⟩, ⟨16,0,false,(22579/62500)⟩, ⟨43,7,true,(402757/1000000)⟩, ⟨17,6,false,(209663/250000)⟩, ⟨18,9,true,(204887/500000)⟩, ⟨44,8,false,(21881/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((5851/40000),(22579/62500)), ((130129/1000000),(218383/1000000)), ((174177/250000),(380949/500000)), ((187171/250000),(792321/1000000)), ((174177/250000),(29263/40000)), ((174177/250000),(845373/1000000)), ((358749/500000),(209663/250000)), ((402757/1000000),(119053/200000)), ((22373/62500),(246821/500000)), ((227459/500000),(314251/500000)), ((876733/1000000),1), ((29441/200000),(33717/100000)), ((130129/1000000),(161333/1000000)), ((918483/1000000),1)]
def cutGroup9 : List Cut := [⟨44,11,false,(33717/100000)⟩, ⟨19,9,false,(674999/1000000)⟩, ⟨21,8,false,(246821/500000)⟩, ⟨45,9,true,(415981/1000000)⟩, ⟨46,7,false,(597083/1000000)⟩, ⟨22,9,false,(314251/500000)⟩, ⟨47,7,false,(119053/200000)⟩, ⟨24,9,true,(227459/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((5851/40000),(22579/62500)), ((130129/1000000),(218383/1000000)), ((174177/250000),(380949/500000)), ((187171/250000),(792321/1000000)), ((174177/250000),(29263/40000)), ((187171/250000),(845373/1000000)), ((197427/250000),(209663/250000)), ((414697/1000000),(107689/200000)), ((410261/1000000),(223963/500000)), ((141861/250000),(314251/500000)), ((876733/1000000),1), ((29441/200000),(33717/100000)), ((130129/1000000),(161333/1000000)), ((918483/1000000),1)]
def cutGroup10 : List Cut := [⟨25,7,false,(107689/200000)⟩, ⟨48,8,false,(223963/500000)⟩, ⟨26,8,true,(22787/62500)⟩, ⟨27,6,true,(197427/250000)⟩, ⟨49,8,true,(410261/1000000)⟩, ⟨49,9,true,(141861/250000)⟩, ⟨50,7,true,(414697/1000000)⟩, ⟨29,5,true,(187171/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨51,0,true,(29441/200000)⟩, ⟨32,0,false,(134463/500000)⟩, ⟨32,12,true,(26641/200000)⟩, ⟨33,1,true,(26641/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  exact coordinate_false p hbox hs hstate91


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmmmpmppm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmppmp
