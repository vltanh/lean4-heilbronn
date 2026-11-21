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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmmpmpm

/-! The scalar contradiction of the BC/FS route Rpmppmmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmpmpmp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-197693174991/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8348249601601/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-34869640567/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((19702405146437/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-145962993/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3945686978253/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((4373903191443/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4219913869/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-18575280711/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15439147731/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2695859791443/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-2257255757/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2474343479180899/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨469, false, (5224113867/7875125000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨24, false, (19083889243583/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6729499189/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (2762173995331/12550000000000)⟩, ⟨134, true, (24968151/50200000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4102398533749/10040000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (976413779/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨29, true, (6189057/62750000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2247229091/12600200000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (5845233866251/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((5845233866251/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (10237049571/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((10237049571/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (5224113867/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((5224113867/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (5138764493741/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((5138764493741/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (6458292413/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((6458292413/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (13102449573/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((13102449573/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (10352970909/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10352970909/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (6458292413/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((6458292413/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (8341833999533/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((8341833999533/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (13117389093/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((13117389093/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (10352970909/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10352970909/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51622726799/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51622726799/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (19083889243583/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((19083889243583/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6729499189/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6729499189/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (35712199/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-35712199/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (2762173995331/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-2762173995331/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (24968151/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-24968151/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4102398533749/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4102398533749/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (976413779/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-976413779/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (574972079681/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-574972079681/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (6189057/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-6189057/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2247229091/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2247229091/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,1,8⟩
def clause : Clause := [[(-1,[239, 189]), (-1,[129, 389]), (1,[289, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 8 2 4 5 9
def clause : Clause := [[(-1,[245, 89]), (-1,[459, 28]), (-1,[259, 48]), (1,[249, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 7 0 6 8 9
def clause : Clause := [[(-1,[68, 279]), (-1,[689, 27]), (-1,[89, 267]), (1,[69, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    signed_clause hs C102.terms (by simpa [C102.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C111.terms (by
      have h := p.upper_area.1
      norm_num [C111.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 63, 47], ⟨245, true, (58563/200000)⟩⟩, ⟨.polynomial 1, [96, 59, 90, 72, 16], ⟨28, true, (12237/125000)⟩⟩, ⟨.polynomial 2, [96, 63, 94, 67, 15], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [77, 69, 74, 72, 10], ⟨234, true, (4351/40000)⟩⟩, ⟨.polynomial 4, [73, 67, 72, 68, 18], ⟨126, true, (154271/1000000)⟩⟩, ⟨.polynomial 5, [73, 67, 70, 68, 19], ⟨269, true, (136137/1000000)⟩⟩, ⟨.polynomial 6, [94, 59, 92, 60, 33], ⟨356, true, (32243/200000)⟩⟩, ⟨.polynomial 7, [3, 48, 76, 62, 12], ⟨248, true, (108261/1000000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (108261/1000000)⟩, ⟨356, true, (32243/200000)⟩, ⟨269, true, (136137/1000000)⟩, ⟨126, true, (154271/1000000)⟩, ⟨234, true, (4351/40000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (12237/125000)⟩, ⟨245, true, (58563/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 52, 73, 53, 22], ⟨489, true, (14031/125000)⟩⟩, ⟨.polynomial 9, [76, 49, 74, 51, 22], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [103, 3, 98, 73, 27], ⟨56, true, (54599/500000)⟩⟩, ⟨.polynomial 11, [78, 46, 70, 53, 19], ⟨478, true, (109483/1000000)⟩⟩, ⟨.polynomial 12, [10, 61, 87, 83, 18], ⟨38, true, (52399/500000)⟩⟩, ⟨.polynomial 13, [11, 44, 89, 71, 31], ⟨268, true, (52399/500000)⟩⟩, ⟨.polynomial 14, [1, 47, 92, 63, 32], ⟨138, true, (15271/125000)⟩⟩, ⟨.polynomial 15, [12, 48, 92, 73, 33], ⟨129, true, (53249/500000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (53249/500000)⟩, ⟨138, true, (15271/125000)⟩, ⟨268, true, (52399/500000)⟩, ⟨38, true, (52399/500000)⟩, ⟨478, true, (109483/1000000)⟩, ⟨56, true, (54599/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨489, true, (14031/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [100, 46, 91, 66, 19], ⟨79, true, (138121/1000000)⟩⟩, ⟨.polynomial 17, [87, 50, 1, 66, 23], ⟨139, true, (122709/1000000)⟩⟩, ⟨.polynomial 18, [88, 48, 76, 68, 21], ⟨279, true, (138121/1000000)⟩⟩, ⟨.polynomial 19, [84, 57, 3, 63, 28], ⟨149, true, (98867/1000000)⟩⟩, ⟨.polynomial 20, [53, 115, 78, 107, 4, 7, 45], ⟨128, true, (280817/1000000)⟩⟩, ⟨.polynomial 21, [55, 109, 71, 102, 3, 101, 41], ⟨137, true, (1101/8000)⟩⟩, ⟨.polynomial 22, [52, 110, 71, 102, 72, 101, 42], ⟨378, true, (41003/250000)⟩⟩, ⟨.polynomial 23, [53, 12, 54, 103, 55, 102, 43], ⟨678, true, (98379/1000000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (98379/1000000)⟩, ⟨378, true, (41003/250000)⟩, ⟨137, true, (1101/8000)⟩, ⟨128, true, (280817/1000000)⟩, ⟨149, true, (98867/1000000)⟩, ⟨279, true, (138121/1000000)⟩, ⟨139, true, (122709/1000000)⟩, ⟨79, true, (138121/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [1, 101, 54, 111, 74, 102, 27], ⟨17, true, (25623/250000)⟩⟩, ⟨.polynomial 25, [24, 8, 69, 115, 90, 105, 34], ⟨47, true, (150911/1000000)⟩⟩, ⟨.polynomial 26, [83, 102, 69, 13, 79, 108, 45], ⟨346, true, (67359/500000)⟩⟩, ⟨.polynomial 27, [114, 90, 80, 120, 113, 91, 44], ⟨16, true, (13369/125000)⟩⟩, ⟨.polynomial 28, [104, 90, 59, 121, 103, 91, 38], ⟨69, true, (17069/100000)⟩⟩, ⟨.polynomial 29, [112, 14, 105, 86, 111, 82, 56], ⟨468, true, (63307/500000)⟩⟩, ⟨.polynomial 30, [29, 83, 93, 87, 98, 84, 46], ⟨456, true, (191541/1000000)⟩⟩, ⟨.polynomial 31, [99, 9, 91, 88, 98, 84, 47], ⟨467, true, (16099/125000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (16099/125000)⟩, ⟨456, true, (191541/1000000)⟩, ⟨468, true, (63307/500000)⟩, ⟨69, true, (17069/100000)⟩, ⟨16, true, (13369/125000)⟩, ⟨346, true, (67359/500000)⟩, ⟨47, true, (150911/1000000)⟩, ⟨17, true, (25623/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 118, 107, 85, 109, 83, 51], ⟨369, true, (131659/1000000)⟩⟩, ⟨.polynomial 33, [12, 83, 66, 105, 17, 10, 39], ⟨137, true, (138533/1000000)⟩⟩, ⟨.polynomial 34, [122, 76, 114, 91, 119, 82, 58], ⟨357, true, (35641/200000)⟩⟩, ⟨.polynomial 35, [129, 74, 104, 115, 127, 81, 59], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 36, [118, 73, 27, 116, 111, 82, 59], ⟨578, true, (24237/200000)⟩⟩, ⟨.polynomial 37, [108, 73, 86, 32, 95, 90, 52], ⟨168, true, (154361/1000000)⟩⟩, ⟨.polynomial 38, [36, 70, 113, 98, 35, 14, 44], ⟨67, true, (95611/1000000)⟩⟩, ⟨.polynomial 39, [108, 71, 19, 99, 23, 7, 51], ⟨167, true, (3991/40000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (3991/40000)⟩, ⟨67, true, (95611/1000000)⟩, ⟨168, true, (154361/1000000)⟩, ⟨578, true, (24237/200000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨357, true, (35641/200000)⟩, ⟨137, true, (138533/1000000)⟩, ⟨369, true, (131659/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (3991/40000)⟩, ⟨67, true, (95611/1000000)⟩, ⟨168, true, (154361/1000000)⟩, ⟨578, true, (24237/200000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨357, true, (35641/200000)⟩, ⟨137, true, (138533/1000000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨467, true, (16099/125000)⟩, ⟨456, true, (191541/1000000)⟩, ⟨468, true, (63307/500000)⟩, ⟨69, true, (17069/100000)⟩, ⟨16, true, (13369/125000)⟩, ⟨346, true, (67359/500000)⟩, ⟨47, true, (150911/1000000)⟩, ⟨17, true, (25623/250000)⟩, ⟨678, true, (98379/1000000)⟩, ⟨378, true, (41003/250000)⟩, ⟨149, true, (98867/1000000)⟩, ⟨279, true, (138121/1000000)⟩, ⟨79, true, (138121/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨268, true, (52399/500000)⟩, ⟨38, true, (52399/500000)⟩, ⟨478, true, (109483/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨356, true, (32243/200000)⟩, ⟨269, true, (136137/1000000)⟩, ⟨126, true, (154271/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (12237/125000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨469, false, (5224113867/7875125000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨24, false, (19083889243583/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (2762173995331/12550000000000)⟩, ⟨134, true, (24968151/50200000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 26, 27, 28, 30, 33, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 82, 84, 85, 86, 88, 90, 92, 93, 94, 95, 96, 97, 98, 100, 103, 105, 107, 108, 109, 111, 113, 115, 116, 117, 120, 123, 126, 128, 130, 131, 132, 134, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [87, 61, 69, 27, 85, 65, 33], ⟨127, true, (155493/1000000)⟩⟩, ⟨.polynomial 41, [96, 13, 77], ⟨13, true, (36619/125000)⟩⟩, ⟨.polynomial 42, [97, 3, 77], ⟨37, true, (281611/1000000)⟩⟩, ⟨.polynomial 43, [98, 14, 10], ⟨39, true, (395349/1000000)⟩⟩, ⟨.polynomial 44, [18, 19, 73], ⟨14, true, (346403/1000000)⟩⟩, ⟨.polynomial 45, [99, 96, 15], ⟨48, true, (156307/500000)⟩⟩, ⟨.polynomial 46, [99, 21, 74], ⟨15, true, (72123/250000)⟩⟩, ⟨.polynomial 47, [100, 27, 73], ⟨59, true, (324121/1000000)⟩⟩]
def state5 : List Endpoint := [⟨59, true, (324121/1000000)⟩, ⟨15, true, (72123/250000)⟩, ⟨48, true, (156307/500000)⟩, ⟨14, true, (346403/1000000)⟩, ⟨39, true, (395349/1000000)⟩, ⟨37, true, (281611/1000000)⟩, ⟨13, true, (36619/125000)⟩, ⟨127, true, (155493/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [20, 99, 10], ⟨18, true, (354313/1000000)⟩⟩, ⟨.polynomial 49, [98, 37, 85], ⟨123, true, (340271/1000000)⟩⟩, ⟨.polynomial 50, [99, 37, 17], ⟨239, true, (90199/250000)⟩⟩, ⟨.polynomial 51, [97, 94, 20], ⟨245, true, (377541/1000000)⟩⟩, ⟨.polynomial 52, [16, 31, 78], ⟨259, true, (18139/50000)⟩⟩, ⟨.polynomial 53, [95, 35, 29], ⟨278, true, (296177/1000000)⟩⟩, ⟨.polynomial 54, [33, 51, 74], ⟨278, false, (322687/500000)⟩⟩, ⟨.polynomial 55, [20, 89, 81], ⟨359, true, (72841/200000)⟩⟩]
def state6 : List Endpoint := [⟨359, true, (72841/200000)⟩, ⟨278, false, (322687/500000)⟩, ⟨278, true, (296177/1000000)⟩, ⟨259, true, (18139/50000)⟩, ⟨245, true, (377541/1000000)⟩, ⟨239, true, (90199/250000)⟩, ⟨123, true, (340271/1000000)⟩, ⟨18, true, (354313/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [33, 90, 76], ⟨389, true, (87503/250000)⟩⟩, ⟨.polynomial 57, [86, 25, 17], ⟨146, true, (321567/1000000)⟩⟩, ⟨.polynomial 58, [87, 42, 82], ⟨148, true, (295483/1000000)⟩⟩, ⟨.polynomial 59, [27, 44, 80], ⟨469, true, (325031/1000000)⟩⟩, ⟨.polynomial 60, [14, 79], ⟨248, true, (126741/1000000)⟩⟩, ⟨.polynomial 61, [19, 77], ⟨17, true, (53853/500000)⟩⟩, ⟨.polynomial 62, [3, 53], ⟨489, true, (63661/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 36, 117, 118, 116, 28, 95], ⟨567, true, (10267/100000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (10267/100000)⟩, ⟨489, true, (63661/500000)⟩, ⟨17, true, (53853/500000)⟩, ⟨248, true, (126741/1000000)⟩, ⟨469, true, (325031/1000000)⟩, ⟨148, true, (295483/1000000)⟩, ⟨146, true, (321567/1000000)⟩, ⟨389, true, (87503/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [81, 100, 36, 119, 18, 102, 5], ⟨468, true, (76239/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [82, 101, 37, 120, 45, 99, 88], ⟨679, true, (49679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 102, 38, 121, 116, 9, 88], ⟨689, true, (69797/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [81, 96, 5, 41, 19, 97, 94], ⟨579, true, (24309/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [80, 96, 6, 121, 126, 111, 56], ⟨267, true, (101633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [81, 97, 7, 122, 23, 100, 10], ⟨478, true, (76239/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [80, 2, 50, 123, 130, 18, 114], ⟨247, true, (3581/10000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [81, 3, 51, 124, 125, 40, 11], ⟨467, true, (73159/500000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (73159/500000)⟩, ⟨247, true, (3581/10000)⟩, ⟨478, true, (76239/500000)⟩, ⟨267, true, (101633/1000000)⟩, ⟨579, true, (24309/200000)⟩, ⟨689, true, (69797/200000)⟩, ⟨679, true, (49679/500000)⟩, ⟨468, true, (76239/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 34, 123, 44, 133, 22, 120], ⟨236, true, (123539/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [81, 6, 44, 124, 63, 114], ⟨268, true, (56307/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [81, 60, 117, 1, 131, 31, 127], ⟨67, true, (58147/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [81, 111, 63, 2, 21, 52, 99], ⟨678, true, (34557/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [82, 112, 64, 3, 117, 19, 98], ⟨689, true, (354077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [81, 46, 120, 123, 136, 32, 30], ⟨16, true, (155807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [82, 47, 121, 124, 122, 25], ⟨269, true, (147859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [83, 48, 122, 125, 82, 112], ⟨146, false, (76743/125000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (76743/125000)⟩, ⟨269, true, (147859/1000000)⟩, ⟨16, true, (155807/1000000)⟩, ⟨689, true, (354077/1000000)⟩, ⟨678, true, (34557/250000)⟩, ⟨67, true, (58147/500000)⟩, ⟨268, true, (56307/500000)⟩, ⟨236, true, (123539/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨146, false, (76743/125000)⟩, ⟨269, true, (147859/1000000)⟩, ⟨16, true, (155807/1000000)⟩, ⟨689, true, (354077/1000000)⟩, ⟨678, true, (34557/250000)⟩, ⟨67, true, (58147/500000)⟩, ⟨268, true, (56307/500000)⟩, ⟨236, true, (123539/1000000)⟩, ⟨467, true, (73159/500000)⟩, ⟨247, true, (3581/10000)⟩, ⟨478, true, (76239/500000)⟩, ⟨267, true, (101633/1000000)⟩, ⟨679, true, (49679/500000)⟩, ⟨468, true, (76239/500000)⟩, ⟨567, true, (10267/100000)⟩, ⟨489, true, (63661/500000)⟩, ⟨248, true, (126741/1000000)⟩, ⟨469, true, (325031/1000000)⟩, ⟨146, true, (321567/1000000)⟩, ⟨389, true, (87503/250000)⟩, ⟨359, true, (72841/200000)⟩, ⟨278, false, (322687/500000)⟩, ⟨245, true, (377541/1000000)⟩, ⟨239, true, (90199/250000)⟩, ⟨18, true, (354313/1000000)⟩, ⟨39, true, (395349/1000000)⟩, ⟨13, true, (36619/125000)⟩, ⟨127, true, (155493/1000000)⟩, ⟨168, true, (154361/1000000)⟩, ⟨578, true, (24237/200000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨137, true, (138533/1000000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨456, true, (191541/1000000)⟩, ⟨47, true, (150911/1000000)⟩, ⟨149, true, (98867/1000000)⟩, ⟨279, true, (138121/1000000)⟩, ⟨79, true, (138121/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨38, true, (52399/500000)⟩, ⟨356, true, (32243/200000)⟩, ⟨126, true, (154271/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨24, false, (19083889243583/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (2762173995331/12550000000000)⟩, ⟨134, true, (24968151/50200000)⟩, ⟨289, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 28, 29, 31, 36, 38, 39, 42, 43, 44, 46, 47, 49, 54, 58, 59, 60, 61, 63, 66, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 107, 108, 109, 110, 111, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136, 138, 139, 140, 141] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [55, 33, 86, 88, 53, 76], ⟨469, false, (618213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 76, 28, 10, 55], ⟨127, false, (85079/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 77, 29, 11, 89, 37], ⟨479, true, (114029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [56, 20, 4, 91, 93, 85, 22], ⟨368, true, (12027/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [57, 1, 40, 13, 20, 89], ⟨278, true, (37939/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 2, 41, 14, 95, 87, 24], ⟨378, true, (49501/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [27, 10, 12, 17, 48, 43, 97], ⟨69, true, (101179/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [28, 11, 13, 18, 45, 78, 77], ⟨169, true, (62591/500000)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (62591/500000)⟩, ⟨69, true, (101179/500000)⟩, ⟨378, true, (49501/250000)⟩, ⟨278, true, (37939/125000)⟩, ⟨368, true, (12027/100000)⟩, ⟨479, true, (114029/1000000)⟩, ⟨127, false, (85079/200000)⟩, ⟨469, false, (618213/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 11, 9, 14, 30, 85, 84], ⟨456, true, (41589/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [57, 78, 45, 4, 31, 86, 85], ⟨457, true, (123191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 85, 41, 93, 30, 86, 83], ⟨579, true, (7611/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 8, 90, 94, 91, 29, 3], ⟨167, true, (127557/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [57, 81, 91, 6, 38, 36, 105], ⟨17, true, (79239/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [58, 82, 92, 7, 52, 71], ⟨78, false, (306387/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [59, 83, 93, 8, 39, 105], ⟨79, true, (154637/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [60, 84, 94, 9, 105, 63], ⟨278, false, (614449/1000000)⟩⟩]
def state11 : List Endpoint := [⟨278, false, (614449/1000000)⟩, ⟨79, true, (154637/1000000)⟩, ⟨78, false, (306387/500000)⟩, ⟨17, true, (79239/500000)⟩, ⟨167, true, (127557/1000000)⟩, ⟨579, true, (7611/62500)⟩, ⟨457, true, (123191/1000000)⟩, ⟨456, true, (41589/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [61, 85, 95, 10, 39, 101], ⟨279, true, (37433/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [17, 5, 25, 92, 117, 116, 115], ⟨27, true, (32911/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [17, 30, 15, 26, 107, 59, 56], ⟨127, true, (209731/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 91, 48, 93, 59, 99, 15], ⟨367, true, (10393/100000)⟩⟩, ⟨.polynomial 63, [25, 32], ⟨89, true, (361251/500000)⟩⟩, ⟨.polynomial 64, [32, 9], ⟨124, true, (18401/25000)⟩⟩, ⟨.polynomial 65, [33, 34], ⟨249, true, (707841/1000000)⟩⟩, ⟨.polynomial 66, [34, 35], ⟨289, true, (707841/1000000)⟩⟩]
def state12 : List Endpoint := [⟨289, true, (707841/1000000)⟩, ⟨249, true, (707841/1000000)⟩, ⟨124, true, (18401/25000)⟩, ⟨89, true, (361251/500000)⟩, ⟨367, true, (10393/100000)⟩, ⟨127, true, (209731/1000000)⟩, ⟨27, true, (32911/250000)⟩, ⟨279, true, (37433/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [120, 29, 4], ⟨37, true, (39153/125000)⟩⟩, ⟨.polynomial 68, [121, 18, 57], ⟨39, true, (427017/1000000)⟩⟩, ⟨.polynomial 69, [121, 118, 39], ⟨48, true, (169239/500000)⟩⟩, ⟨.polynomial 70, [61, 12, 24], ⟨49, true, (419577/1000000)⟩⟩, ⟨.polynomial 71, [33, 120, 32], ⟨78, true, (173761/500000)⟩⟩, ⟨.polynomial 72, [87, 121, 32], ⟨69, false, (214709/500000)⟩⟩, ⟨.polynomial 73, [37, 71, 110], ⟨123, true, (37081/100000)⟩⟩, ⟨.polynomial 74, [38, 42, 11], ⟨237, true, (164551/500000)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (164551/500000)⟩, ⟨123, true, (37081/100000)⟩, ⟨69, false, (214709/500000)⟩, ⟨78, true, (173761/500000)⟩, ⟨49, true, (419577/1000000)⟩, ⟨48, true, (169239/500000)⟩, ⟨39, true, (427017/1000000)⟩, ⟨37, true, (39153/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [39, 33, 64], ⟨239, true, (403057/1000000)⟩⟩, ⟨.polynomial 0, [121, 119, 24], ⟨245, true, (78789/200000)⟩⟩, ⟨.polynomial 76, [88, 15, 109], ⟨247, false, (143441/250000)⟩⟩, ⟨.polynomial 77, [65, 18, 24], ⟨259, true, (403167/1000000)⟩⟩, ⟨.polynomial 78, [77, 42, 64], ⟨128, true, (210623/500000)⟩⟩, ⟨.polynomial 79, [48, 43, 41], ⟨278, true, (14099/40000)⟩⟩, ⟨.polynomial 80, [32, 117, 107], ⟨389, true, (96001/250000)⟩⟩, ⟨.polynomial 81, [114, 49, 111], ⟨148, true, (169239/500000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (169239/500000)⟩, ⟨389, true, (96001/250000)⟩, ⟨278, true, (14099/40000)⟩, ⟨128, true, (210623/500000)⟩, ⟨259, true, (403167/1000000)⟩, ⟨247, false, (143441/250000)⟩, ⟨245, true, (78789/200000)⟩, ⟨239, true, (403057/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨148, true, (169239/500000)⟩, ⟨389, true, (96001/250000)⟩, ⟨278, true, (14099/40000)⟩, ⟨128, true, (210623/500000)⟩, ⟨259, true, (403167/1000000)⟩, ⟨247, false, (143441/250000)⟩, ⟨245, true, (78789/200000)⟩, ⟨239, true, (403057/1000000)⟩, ⟨237, true, (164551/500000)⟩, ⟨123, true, (37081/100000)⟩, ⟨69, false, (214709/500000)⟩, ⟨78, true, (173761/500000)⟩, ⟨49, true, (419577/1000000)⟩, ⟨48, true, (169239/500000)⟩, ⟨39, true, (427017/1000000)⟩, ⟨37, true, (39153/125000)⟩, ⟨289, true, (707841/1000000)⟩, ⟨249, true, (707841/1000000)⟩, ⟨124, true, (18401/25000)⟩, ⟨89, true, (361251/500000)⟩, ⟨127, true, (209731/1000000)⟩, ⟨27, true, (32911/250000)⟩, ⟨278, false, (614449/1000000)⟩, ⟨78, false, (306387/500000)⟩, ⟨17, true, (79239/500000)⟩, ⟨167, true, (127557/1000000)⟩, ⟨579, true, (7611/62500)⟩, ⟨457, true, (123191/1000000)⟩, ⟨456, true, (41589/200000)⟩, ⟨169, true, (62591/500000)⟩, ⟨69, true, (101179/500000)⟩, ⟨378, true, (49501/250000)⟩, ⟨368, true, (12027/100000)⟩, ⟨479, true, (114029/1000000)⟩, ⟨127, false, (85079/200000)⟩, ⟨469, false, (618213/1000000)⟩, ⟨146, false, (76743/125000)⟩, ⟨16, true, (155807/1000000)⟩, ⟨689, true, (354077/1000000)⟩, ⟨678, true, (34557/250000)⟩, ⟨67, true, (58147/500000)⟩, ⟨236, true, (123539/1000000)⟩, ⟨467, true, (73159/500000)⟩, ⟨247, true, (3581/10000)⟩, ⟨267, true, (101633/1000000)⟩, ⟨679, true, (49679/500000)⟩, ⟨567, true, (10267/100000)⟩, ⟨489, true, (63661/500000)⟩, ⟨248, true, (126741/1000000)⟩, ⟨149, true, (98867/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨24, false, (19083889243583/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24968151/50200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 51, 52, 54, 55, 56, 75, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 126, 128, 130, 132, 133, 134, 135, 137, 138, 139, 140, 141] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [42, 33, 45], ⟨469, true, (71941/200000)⟩⟩, ⟨.polynomial 83, [84, 47, 26], ⟨156, true, (323227/1000000)⟩⟩, ⟨.polynomial 84, [48, 28, 47], ⟨569, true, (80951/250000)⟩⟩, ⟨.polynomial 1, [107, 19, 54, 98, 68], ⟨28, true, (50087/500000)⟩⟩, ⟨.polynomial 2, [107, 54, 106, 21, 67], ⟨29, true, (27251/250000)⟩⟩, ⟨.polynomial 3, [14, 53, 100, 23, 63], ⟨234, true, (69389/500000)⟩⟩, ⟨.polynomial 85, [24, 50, 100, 26, 11], ⟨126, true, (41093/250000)⟩⟩, ⟨.polynomial 7, [1, 7, 25, 98, 63], ⟨248, true, (131689/1000000)⟩⟩]
def state15 : List Endpoint := [⟨248, true, (131689/1000000)⟩, ⟨126, true, (41093/250000)⟩, ⟨234, true, (69389/500000)⟩, ⟨29, true, (27251/250000)⟩, ⟨28, true, (50087/500000)⟩, ⟨569, true, (80951/250000)⟩, ⟨156, true, (323227/1000000)⟩, ⟨469, true, (71941/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [51, 57, 25, 92, 71], ⟨479, true, (57749/500000)⟩⟩, ⟨.polynomial 86, [108, 47, 105, 8, 19], ⟨468, true, (30917/200000)⟩⟩, ⟨.polynomial 11, [53, 91, 12, 94, 44], ⟨478, true, (77673/500000)⟩⟩, ⟨.polynomial 12, [7, 12, 30, 106, 68], ⟨38, true, (30137/250000)⟩⟩, ⟨.polynomial 13, [8, 50, 108, 28, 79], ⟨268, true, (28893/250000)⟩⟩, ⟨.polynomial 15, [8, 92, 110, 29, 80], ⟨129, true, (54901/500000)⟩⟩, ⟨.polynomial 87, [28, 93, 111, 15, 81], ⟨139, true, (176669/1000000)⟩⟩, ⟨.polynomial 16, [29, 93, 34, 103, 69], ⟨79, true, (81589/500000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (81589/500000)⟩, ⟨139, true, (176669/1000000)⟩, ⟨129, true, (54901/500000)⟩, ⟨268, true, (28893/250000)⟩, ⟨38, true, (30137/250000)⟩, ⟨478, true, (77673/500000)⟩, ⟨468, true, (30917/200000)⟩, ⟨479, true, (57749/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 18, [23, 94, 32, 104, 70], ⟨279, true, (2464/15625)⟩⟩, ⟨.polynomial 19, [34, 99, 3, 102, 76], ⟨149, true, (20197/200000)⟩⟩, ⟨.polynomial 88, [113, 48, 19, 119, 25, 114, 75], ⟨36, true, (104981/1000000)⟩⟩, ⟨.polynomial 25, [25, 3, 104, 40, 36, 117, 78], ⟨47, true, (189053/1000000)⟩⟩, ⟨.polynomial 89, [26, 39, 105, 16, 24, 33, 82], ⟨58, true, (491053/1000000)⟩⟩, ⟨.polynomial 90, [65, 40, 66, 17, 4, 117, 44], ⟨269, true, (20001/125000)⟩⟩, ⟨.polynomial 91, [112, 118, 20, 10, 111, 1, 90], ⟨356, true, (36537/200000)⟩⟩, ⟨.polynomial 92, [103, 17, 111, 41, 8, 66, 85], ⟨137, true, (165001/1000000)⟩⟩]
def state17 : List Endpoint := [⟨137, true, (165001/1000000)⟩, ⟨356, true, (36537/200000)⟩, ⟨269, true, (20001/125000)⟩, ⟨58, true, (491053/1000000)⟩, ⟨47, true, (189053/1000000)⟩, ⟨36, true, (104981/1000000)⟩, ⟨149, true, (20197/200000)⟩, ⟨279, true, (2464/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [120, 7, 62, 45, 43, 68, 46], ⟨69, true, (219233/1000000)⟩⟩, ⟨.polynomial 31, [119, 1, 69, 117, 68, 114, 91], ⟨467, true, (75151/500000)⟩⟩, ⟨.polynomial 32, [105, 7, 45, 115, 123, 58, 94], ⟨369, true, (71493/500000)⟩⟩, ⟨.polynomial 94, [45, 59, 27, 68, 19, 116, 85], ⟨346, true, (857/5000)⟩⟩, ⟨.polynomial 33, [31, 116, 107, 36, 14, 59, 85], ⟨137, true, (87129/500000)⟩⟩, ⟨.polynomial 34, [129, 113, 127, 121, 44, 116, 102], ⟨357, true, (91909/500000)⟩⟩, ⟨.polynomial 95, [74, 12, 75, 48, 8, 114, 66], ⟨279, true, (20009/125000)⟩⟩, ⟨.polynomial 96, [126, 22, 32, 74, 38, 20, 88], ⟨347, true, (240579/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (240579/1000000)⟩, ⟨279, true, (20009/125000)⟩, ⟨357, true, (91909/500000)⟩, ⟨137, true, (87129/500000)⟩, ⟨346, true, (857/5000)⟩, ⟨369, true, (71493/500000)⟩, ⟨467, true, (75151/500000)⟩, ⟨69, true, (219233/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [135, 29, 44, 125, 27, 60, 94], ⟨56, true, (173451/1000000)⟩⟩, ⟨.polynomial 35, [136, 116, 51, 131, 135, 60, 106], ⟨257, true, (7029/50000)⟩⟩, ⟨.polynomial 36, [47, 60, 81, 132, 53, 61, 106], ⟨578, true, (170579/1000000)⟩⟩, ⟨.polynomial 37, [130, 64, 36, 28, 51, 124, 100], ⟨168, true, (18671/100000)⟩⟩, ⟨.polynomial 98, [42, 116, 121, 56, 40, 120, 98], ⟨157, true, (10683/100000)⟩⟩, ⟨.polynomial 99, [43, 75, 122, 24, 41, 27, 99], ⟨568, true, (24251/100000)⟩⟩, ⟨.polynomial 40, [56, 83, 122, 16, 81, 67, 73], ⟨127, true, (214877/1000000)⟩⟩, ⟨.polynomial 44, [19, 63, 123], ⟨14, true, (440531/1000000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (440531/1000000)⟩, ⟨127, true, (214877/1000000)⟩, ⟨568, true, (24251/100000)⟩, ⟨157, true, (10683/100000)⟩, ⟨168, true, (18671/100000)⟩, ⟨578, true, (170579/1000000)⟩, ⟨257, true, (7029/50000)⟩, ⟨56, true, (173451/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨14, true, (440531/1000000)⟩, ⟨127, true, (214877/1000000)⟩, ⟨568, true, (24251/100000)⟩, ⟨157, true, (10683/100000)⟩, ⟨168, true, (18671/100000)⟩, ⟨578, true, (170579/1000000)⟩, ⟨257, true, (7029/50000)⟩, ⟨56, true, (173451/1000000)⟩, ⟨347, true, (240579/1000000)⟩, ⟨279, true, (20009/125000)⟩, ⟨357, true, (91909/500000)⟩, ⟨137, true, (87129/500000)⟩, ⟨346, true, (857/5000)⟩, ⟨369, true, (71493/500000)⟩, ⟨467, true, (75151/500000)⟩, ⟨69, true, (219233/1000000)⟩, ⟨356, true, (36537/200000)⟩, ⟨269, true, (20001/125000)⟩, ⟨47, true, (189053/1000000)⟩, ⟨36, true, (104981/1000000)⟩, ⟨149, true, (20197/200000)⟩, ⟨79, true, (81589/500000)⟩, ⟨129, true, (54901/500000)⟩, ⟨268, true, (28893/250000)⟩, ⟨38, true, (30137/250000)⟩, ⟨478, true, (77673/500000)⟩, ⟨468, true, (30917/200000)⟩, ⟨479, true, (57749/500000)⟩, ⟨126, true, (41093/250000)⟩, ⟨29, true, (27251/250000)⟩, ⟨28, true, (50087/500000)⟩, ⟨389, true, (96001/250000)⟩, ⟨245, true, (78789/200000)⟩, ⟨237, true, (164551/500000)⟩, ⟨78, true, (173761/500000)⟩, ⟨289, true, (707841/1000000)⟩, ⟨249, true, (707841/1000000)⟩, ⟨124, true, (18401/25000)⟩, ⟨89, true, (361251/500000)⟩, ⟨27, true, (32911/250000)⟩, ⟨278, false, (614449/1000000)⟩, ⟨78, false, (306387/500000)⟩, ⟨17, true, (79239/500000)⟩, ⟨167, true, (127557/1000000)⟩, ⟨579, true, (7611/62500)⟩, ⟨457, true, (123191/1000000)⟩, ⟨456, true, (41589/200000)⟩, ⟨378, true, (49501/250000)⟩, ⟨469, false, (618213/1000000)⟩, ⟨16, true, (155807/1000000)⟩, ⟨678, true, (34557/250000)⟩, ⟨67, true, (58147/500000)⟩, ⟨236, true, (123539/1000000)⟩, ⟨267, true, (101633/1000000)⟩, ⟨679, true, (49679/500000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨24, false, (19083889243583/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 35, 36, 41, 46, 48, 51, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 71, 75, 77, 79, 80, 81, 84, 85, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 45, [99, 96, 26], ⟨48, true, (68117/200000)⟩⟩, ⟨.polynomial 46, [99, 43, 4], ⟨15, true, (89577/250000)⟩⟩, ⟨.polynomial 47, [100, 23, 46], ⟨59, true, (188977/500000)⟩⟩, ⟨.polynomial 48, [52, 99, 7], ⟨18, true, (435517/1000000)⟩⟩, ⟨.polynomial 50, [56, 21, 17], ⟨239, true, (426533/1000000)⟩⟩, ⟨.polynomial 100, [71, 6, 91], ⟨247, false, (284309/500000)⟩⟩, ⟨.polynomial 53, [59, 29, 56], ⟨278, true, (355433/1000000)⟩⟩, ⟨.polynomial 101, [15, 18, 93], ⟨134, true, (507837/1000000)⟩⟩]
def state20 : List Endpoint := [⟨134, true, (507837/1000000)⟩, ⟨278, true, (355433/1000000)⟩, ⟨247, false, (284309/500000)⟩, ⟨239, true, (426533/1000000)⟩, ⟨18, true, (435517/1000000)⟩, ⟨59, true, (188977/500000)⟩, ⟨15, true, (89577/250000)⟩, ⟨48, true, (68117/200000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [94, 22, 51], ⟨146, true, (370859/1000000)⟩⟩, ⟨.polynomial 58, [95, 34, 93], ⟨148, true, (170673/500000)⟩⟩, ⟨.polynomial 59, [24, 37, 64], ⟨469, true, (182579/500000)⟩⟩, ⟨.polynomial 60, [10, 91], ⟨248, true, (138081/1000000)⟩⟩, ⟨.polynomial 62, [2, 67], ⟨489, true, (36771/250000)⟩⟩, ⟨.polynomial 102, [11], ⟨13, true, (89577/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [93, 26, 113, 33, 112, 24, 59], ⟨567, true, (4287/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [93, 105, 64, 34, 14, 107, 5], ⟨468, true, (16739/100000)⟩⟩]
def state21 : List Endpoint := [⟨468, true, (16739/100000)⟩, ⟨567, true, (4287/40000)⟩, ⟨13, true, (89577/250000)⟩, ⟨489, true, (36771/250000)⟩, ⟨248, true, (138081/1000000)⟩, ⟨469, true, (182579/500000)⟩, ⟨148, true, (170673/500000)⟩, ⟨146, true, (370859/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 106, 65, 35, 50, 63, 100], ⟨678, true, (153653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [95, 107, 66, 36, 38, 106, 100], ⟨679, true, (12861/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [96, 108, 67, 37, 56, 49, 100], ⟨689, true, (366283/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [95, 105, 61, 37, 16, 106, 104], ⟨579, true, (64097/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [94, 23, 62, 118, 123, 52, 57], ⟨247, true, (185501/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [95, 24, 63, 119, 122, 114, 49], ⟨267, true, (103057/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [96, 25, 64, 120, 21, 110, 12], ⟨478, true, (16807/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [96, 25, 119, 30, 120, 108, 105], ⟨169, true, (129807/1000000)⟩⟩]
def state22 : List Endpoint := [⟨169, true, (129807/1000000)⟩, ⟨478, true, (16807/100000)⟩, ⟨267, true, (103057/1000000)⟩, ⟨247, true, (185501/500000)⟩, ⟨579, true, (64097/500000)⟩, ⟨689, true, (366283/1000000)⟩, ⟨679, true, (12861/125000)⟩, ⟨678, true, (153653/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [96, 4, 45, 122, 123, 70, 13], ⟨467, true, (159769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [66, 8, 121, 76, 129, 58, 120], ⟨236, true, (2013/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [96, 7, 41, 122, 56, 61], ⟨268, true, (116967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [96, 117, 55, 1, 20, 74, 111], ⟨678, true, (156131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [95, 74, 121, 122, 130, 28, 26], ⟨16, true, (35749/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [95, 115, 30, 8, 95], ⟨127, false, (412493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [96, 116, 31, 9, 66, 50], ⟨479, true, (2357/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [25, 6, 9, 125, 68, 32], ⟨126, true, (5267/31250)⟩⟩]
def state23 : List Endpoint := [⟨126, true, (5267/31250)⟩, ⟨479, true, (2357/20000)⟩, ⟨127, false, (412493/1000000)⟩, ⟨16, true, (35749/200000)⟩, ⟨678, true, (156131/1000000)⟩, ⟨268, true, (116967/1000000)⟩, ⟨236, true, (2013/15625)⟩, ⟨467, true, (159769/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨126, true, (5267/31250)⟩, ⟨479, true, (2357/20000)⟩, ⟨127, false, (412493/1000000)⟩, ⟨16, true, (35749/200000)⟩, ⟨678, true, (156131/1000000)⟩, ⟨268, true, (116967/1000000)⟩, ⟨236, true, (2013/15625)⟩, ⟨467, true, (159769/1000000)⟩, ⟨169, true, (129807/1000000)⟩, ⟨478, true, (16807/100000)⟩, ⟨267, true, (103057/1000000)⟩, ⟨247, true, (185501/500000)⟩, ⟨579, true, (64097/500000)⟩, ⟨689, true, (366283/1000000)⟩, ⟨679, true, (12861/125000)⟩, ⟨468, true, (16739/100000)⟩, ⟨567, true, (4287/40000)⟩, ⟨13, true, (89577/250000)⟩, ⟨489, true, (36771/250000)⟩, ⟨248, true, (138081/1000000)⟩, ⟨469, true, (182579/500000)⟩, ⟨146, true, (370859/1000000)⟩, ⟨134, true, (507837/1000000)⟩, ⟨278, true, (355433/1000000)⟩, ⟨239, true, (426533/1000000)⟩, ⟨18, true, (435517/1000000)⟩, ⟨568, true, (24251/100000)⟩, ⟨157, true, (10683/100000)⟩, ⟨168, true, (18671/100000)⟩, ⟨578, true, (170579/1000000)⟩, ⟨257, true, (7029/50000)⟩, ⟨347, true, (240579/1000000)⟩, ⟨279, true, (20009/125000)⟩, ⟨369, true, (71493/500000)⟩, ⟨356, true, (36537/200000)⟩, ⟨269, true, (20001/125000)⟩, ⟨36, true, (104981/1000000)⟩, ⟨149, true, (20197/200000)⟩, ⟨79, true, (81589/500000)⟩, ⟨129, true, (54901/500000)⟩, ⟨38, true, (30137/250000)⟩, ⟨29, true, (27251/250000)⟩, ⟨389, true, (96001/250000)⟩, ⟨245, true, (78789/200000)⟩, ⟨78, true, (173761/500000)⟩, ⟨289, true, (707841/1000000)⟩, ⟨124, true, (18401/25000)⟩, ⟨89, true, (361251/500000)⟩, ⟨27, true, (32911/250000)⟩, ⟨278, false, (614449/1000000)⟩, ⟨469, false, (618213/1000000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 34, 35, 36, 37, 38, 40, 41, 45, 48, 49, 51, 52, 53, 54, 56, 61, 63, 64, 66, 67, 69, 70, 71, 72, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [61, 20, 35, 88, 89, 86, 42], ⟨368, true, (30969/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [62, 21, 36, 89, 63, 38], ⟨146, false, (153193/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 3, 34, 13, 91, 88, 44], ⟨378, true, (13511/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [62, 29, 8, 90, 51, 95, 47], ⟨67, true, (66607/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [53, 8, 9, 14, 45, 42, 51], ⟨69, true, (111107/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 18, 40, 10, 48, 87, 86], ⟨456, true, (218763/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [62, 81, 38, 29, 49, 88, 87], ⟨457, true, (124931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 8, 90, 38, 91, 28, 15], ⟨167, true, (135307/1000000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (135307/1000000)⟩, ⟨457, true, (124931/1000000)⟩, ⟨456, true, (218763/1000000)⟩, ⟨69, true, (111107/500000)⟩, ⟨67, true, (66607/500000)⟩, ⟨378, true, (13511/62500)⟩, ⟨146, false, (153193/250000)⟩, ⟨368, true, (30969/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [61, 83, 91, 5, 25, 33, 99], ⟨17, true, (179283/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [62, 84, 92, 6, 49, 75], ⟨78, false, (305269/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 85, 93, 7, 34, 55], ⟨279, true, (161029/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [9, 3, 18, 91, 108, 107, 106], ⟨27, true, (13407/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [62, 26, 13, 19, 58, 12, 51], ⟨127, true, (225223/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 91, 42, 40, 47, 97, 12], ⟨367, true, (53663/500000)⟩⟩, ⟨.polynomial 63, [10, 28], ⟨89, true, (92869/125000)⟩⟩, ⟨.polynomial 64, [25, 7], ⟨124, true, (372607/500000)⟩⟩]
def state25 : List Endpoint := [⟨124, true, (372607/500000)⟩, ⟨89, true, (92869/125000)⟩, ⟨367, true, (53663/500000)⟩, ⟨127, true, (225223/1000000)⟩, ⟨27, true, (13407/100000)⟩, ⟨279, true, (161029/1000000)⟩, ⟨78, false, (305269/500000)⟩, ⟨17, true, (179283/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 65, [26, 30], ⟨249, true, (142559/200000)⟩⟩, ⟨.polynomial 66, [27, 31], ⟨289, true, (142559/200000)⟩⟩, ⟨.polynomial 67, [54, 14, 4], ⟨37, true, (345521/1000000)⟩⟩, ⟨.polynomial 69, [112, 109, 34], ⟨48, true, (35339/100000)⟩⟩, ⟨.polynomial 71, [16, 110, 24], ⟨78, true, (76469/200000)⟩⟩, ⟨.polynomial 72, [87, 111, 16], ⟨689, false, (561281/1000000)⟩⟩, ⟨.polynomial 73, [28, 22, 106], ⟨123, true, (48797/125000)⟩⟩, ⟨.polynomial 74, [29, 33, 9], ⟨237, true, (67843/200000)⟩⟩]
def state26 : List Endpoint := [⟨237, true, (67843/200000)⟩, ⟨123, true, (48797/125000)⟩, ⟨689, false, (561281/1000000)⟩, ⟨78, true, (76469/200000)⟩, ⟨48, true, (35339/100000)⟩, ⟨37, true, (345521/1000000)⟩, ⟨289, true, (142559/200000)⟩, ⟨249, true, (142559/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [30, 59, 57], ⟨239, true, (215913/500000)⟩⟩, ⟨.polynomial 0, [113, 112, 19], ⟨245, true, (404763/1000000)⟩⟩, ⟨.polynomial 76, [88, 13, 106], ⟨247, false, (8723/15625)⟩⟩, ⟨.polynomial 77, [57, 16, 39], ⟨259, true, (429803/1000000)⟩⟩, ⟨.polynomial 78, [28, 33, 56], ⟨128, true, (472221/1000000)⟩⟩, ⟨.polynomial 79, [39, 34, 33], ⟨278, true, (75231/200000)⟩⟩, ⟨.polynomial 80, [27, 113, 105], ⟨389, true, (6284/15625)⟩⟩, ⟨.polynomial 103, [111, 38, 23], ⟨146, true, (97019/250000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (97019/250000)⟩, ⟨389, true, (6284/15625)⟩, ⟨278, true, (75231/200000)⟩, ⟨128, true, (472221/1000000)⟩, ⟨259, true, (429803/1000000)⟩, ⟨247, false, (8723/15625)⟩, ⟨245, true, (404763/1000000)⟩, ⟨239, true, (215913/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 81, [112, 41, 110], ⟨148, true, (35407/100000)⟩⟩, ⟨.polynomial 83, [60, 49, 25], ⟨156, true, (5458/15625)⟩⟩, ⟨.polynomial 84, [50, 46, 48], ⟨569, true, (338257/1000000)⟩⟩, ⟨.polynomial 1, [133, 17, 76, 124, 99], ⟨28, true, (50749/500000)⟩⟩, ⟨.polynomial 2, [133, 75, 132, 19, 98], ⟨29, true, (55291/500000)⟩⟩, ⟨.polynomial 3, [14, 56, 126, 21, 94], ⟨234, true, (74053/500000)⟩⟩, ⟨.polynomial 85, [22, 48, 126, 25, 11], ⟨126, true, (35017/200000)⟩⟩, ⟨.polynomial 7, [1, 6, 23, 125, 94], ⟨248, true, (138899/1000000)⟩⟩]
def state28 : List Endpoint := [⟨248, true, (138899/1000000)⟩, ⟨126, true, (35017/200000)⟩, ⟨234, true, (74053/500000)⟩, ⟨29, true, (55291/500000)⟩, ⟨28, true, (50749/500000)⟩, ⟨569, true, (338257/1000000)⟩, ⟨156, true, (5458/15625)⟩, ⟨148, true, (35407/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨248, true, (138899/1000000)⟩, ⟨126, true, (35017/200000)⟩, ⟨29, true, (55291/500000)⟩, ⟨28, true, (50749/500000)⟩, ⟨569, true, (338257/1000000)⟩, ⟨156, true, (5458/15625)⟩, ⟨148, true, (35407/100000)⟩, ⟨146, true, (97019/250000)⟩, ⟨389, true, (6284/15625)⟩, ⟨278, true, (75231/200000)⟩, ⟨128, true, (472221/1000000)⟩, ⟨259, true, (429803/1000000)⟩, ⟨245, true, (404763/1000000)⟩, ⟨239, true, (215913/500000)⟩, ⟨237, true, (67843/200000)⟩, ⟨689, false, (561281/1000000)⟩, ⟨78, true, (76469/200000)⟩, ⟨48, true, (35339/100000)⟩, ⟨37, true, (345521/1000000)⟩, ⟨289, true, (142559/200000)⟩, ⟨249, true, (142559/200000)⟩, ⟨124, true, (372607/500000)⟩, ⟨89, true, (92869/125000)⟩, ⟨127, true, (225223/1000000)⟩, ⟨27, true, (13407/100000)⟩, ⟨279, true, (161029/1000000)⟩, ⟨78, false, (305269/500000)⟩, ⟨17, true, (179283/1000000)⟩, ⟨457, true, (124931/1000000)⟩, ⟨456, true, (218763/1000000)⟩, ⟨69, true, (111107/500000)⟩, ⟨67, true, (66607/500000)⟩, ⟨378, true, (13511/62500)⟩, ⟨146, false, (153193/250000)⟩, ⟨368, true, (30969/250000)⟩, ⟨127, false, (412493/1000000)⟩, ⟨16, true, (35749/200000)⟩, ⟨678, true, (156131/1000000)⟩, ⟨236, true, (2013/15625)⟩, ⟨467, true, (159769/1000000)⟩, ⟨169, true, (129807/1000000)⟩, ⟨267, true, (103057/1000000)⟩, ⟨247, true, (185501/500000)⟩, ⟨579, true, (64097/500000)⟩, ⟨689, true, (366283/1000000)⟩, ⟨679, true, (12861/125000)⟩, ⟨468, true, (16739/100000)⟩, ⟨489, true, (36771/250000)⟩, ⟨134, true, (507837/1000000)⟩, ⟨157, true, (10683/100000)⟩, ⟨149, true, (20197/200000)⟩, ⟨278, false, (614449/1000000)⟩, ⟨469, false, (618213/1000000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 58, 62, 67, 77, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 104, [12, 50, 21, 82, 62], ⟨145, true, (25141/200000)⟩⟩, ⟨.polynomial 11, [43, 80, 10, 82, 36], ⟨478, true, (42113/250000)⟩⟩, ⟨.polynomial 105, [44, 80, 27, 83, 37], ⟨479, true, (2399/20000)⟩⟩, ⟨.polynomial 12, [6, 11, 25, 93, 60], ⟨38, true, (62701/500000)⟩⟩, ⟨.polynomial 13, [7, 48, 95, 23, 71], ⟨268, true, (59023/500000)⟩⟩, ⟨.polynomial 15, [7, 82, 97, 24, 72], ⟨129, true, (11083/100000)⟩⟩, ⟨.polynomial 106, [36, 82, 28, 51, 21], ⟨79, true, (173009/1000000)⟩⟩, ⟨.polynomial 18, [20, 83, 26, 91, 62], ⟨279, true, (162483/1000000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (162483/1000000)⟩, ⟨79, true, (173009/1000000)⟩, ⟨129, true, (11083/100000)⟩, ⟨268, true, (59023/500000)⟩, ⟨38, true, (62701/500000)⟩, ⟨479, true, (2399/20000)⟩, ⟨478, true, (42113/250000)⟩, ⟨145, true, (25141/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 19, [28, 88, 2, 90, 67], ⟨149, true, (25431/250000)⟩⟩, ⟨.polynomial 88, [99, 39, 17, 105, 22, 100, 66], ⟨36, true, (112069/1000000)⟩⟩, ⟨.polynomial 25, [22, 3, 92, 34, 30, 103, 69], ⟨47, true, (98797/500000)⟩⟩, ⟨.polynomial 89, [23, 33, 93, 14, 22, 28, 73], ⟨58, true, (527153/1000000)⟩⟩, ⟨.polynomial 90, [53, 34, 57, 15, 4, 103, 38], ⟨269, true, (83631/500000)⟩⟩, ⟨.polynomial 91, [99, 104, 18, 9, 98, 1, 81], ⟨356, true, (48393/250000)⟩⟩, ⟨.polynomial 93, [105, 6, 58, 38, 36, 55, 65], ⟨69, true, (229123/1000000)⟩⟩, ⟨.polynomial 32, [92, 5, 37, 100, 107, 49, 83], ⟨369, true, (18573/125000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (18573/125000)⟩, ⟨69, true, (229123/1000000)⟩, ⟨356, true, (48393/250000)⟩, ⟨269, true, (83631/500000)⟩, ⟨58, true, (527153/1000000)⟩, ⟨47, true, (98797/500000)⟩, ⟨36, true, (112069/1000000)⟩, ⟨149, true, (25431/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 94, [37, 50, 22, 54, 16, 101, 74], ⟨346, true, (181331/1000000)⟩⟩, ⟨.polynomial 33, [27, 101, 94, 31, 11, 49, 74], ⟨137, true, (23177/125000)⟩⟩, ⟨.polynomial 34, [113, 99, 111, 66, 36, 17, 90], ⟨357, true, (191417/1000000)⟩⟩, ⟨.polynomial 95, [60, 10, 64, 40, 6, 100, 52], ⟨279, true, (167619/1000000)⟩⟩, ⟨.polynomial 96, [110, 17, 28, 62, 33, 18, 77], ⟨347, true, (8311/31250)⟩⟩, ⟨.polynomial 35, [119, 70, 42, 114, 118, 49, 93], ⟨257, true, (36763/250000)⟩⟩, ⟨.polynomial 36, [39, 65, 69, 115, 44, 50, 93], ⟨578, true, (182267/1000000)⟩⟩, ⟨.polynomial 37, [113, 63, 31, 24, 42, 108, 88], ⟨168, true, (98791/500000)⟩⟩]
def state31 : List Endpoint := [⟨168, true, (98791/500000)⟩, ⟨578, true, (182267/1000000)⟩, ⟨257, true, (36763/250000)⟩, ⟨347, true, (8311/31250)⟩, ⟨279, true, (167619/1000000)⟩, ⟨357, true, (191417/1000000)⟩, ⟨137, true, (23177/125000)⟩, ⟨346, true, (181331/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 98, [36, 102, 106, 47, 35, 105, 86], ⟨157, true, (1757/15625)⟩⟩, ⟨.polynomial 99, [37, 69, 107, 20, 36, 71, 87], ⟨568, true, (65939/250000)⟩⟩, ⟨.polynomial 40, [47, 71, 107, 13, 68, 66, 78], ⟨127, true, (113543/500000)⟩⟩, ⟨.polynomial 44, [16, 54, 108], ⟨14, true, (469877/1000000)⟩⟩, ⟨.polynomial 46, [121, 55, 3], ⟨15, true, (384731/1000000)⟩⟩, ⟨.polynomial 48, [65, 120, 5], ⟨18, true, (469327/1000000)⟩⟩, ⟨.polynomial 107, [121, 15, 97], ⟨689, false, (138593/250000)⟩⟩, ⟨.polynomial 108, [24, 98, 107], ⟨78, false, (305243/500000)⟩⟩]
def state32 : List Endpoint := [⟨78, false, (305243/500000)⟩, ⟨689, false, (138593/250000)⟩, ⟨18, true, (469327/1000000)⟩, ⟨15, true, (384731/1000000)⟩, ⟨14, true, (469877/1000000)⟩, ⟨127, true, (113543/500000)⟩, ⟨568, true, (65939/250000)⟩, ⟨157, true, (1757/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [70, 33, 117], ⟨123, true, (396917/1000000)⟩⟩, ⟨.polynomial 100, [96, 6, 114], ⟨247, false, (556409/1000000)⟩⟩, ⟨.polynomial 109, [123, 96, 21], ⟨469, false, (616233/1000000)⟩⟩, ⟨.polynomial 53, [76, 30, 72], ⟨278, true, (188617/500000)⟩⟩, ⟨.polynomial 101, [15, 18, 117], ⟨134, true, (34023/62500)⟩⟩, ⟨.polynomial 58, [118, 35, 116], ⟨148, true, (88613/250000)⟩⟩, ⟨.polynomial 59, [77, 35, 83], ⟨469, true, (382607/1000000)⟩⟩, ⟨.polynomial 110, [53, 5], ⟨234, true, (38679/250000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (38679/250000)⟩, ⟨469, true, (382607/1000000)⟩, ⟨148, true, (88613/250000)⟩, ⟨134, true, (34023/62500)⟩, ⟨278, true, (188617/500000)⟩, ⟨469, false, (616233/1000000)⟩, ⟨247, false, (556409/1000000)⟩, ⟨123, true, (396917/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨234, true, (38679/250000)⟩, ⟨469, true, (382607/1000000)⟩, ⟨148, true, (88613/250000)⟩, ⟨134, true, (34023/62500)⟩, ⟨278, true, (188617/500000)⟩, ⟨469, false, (616233/1000000)⟩, ⟨247, false, (556409/1000000)⟩, ⟨123, true, (396917/1000000)⟩, ⟨78, false, (305243/500000)⟩, ⟨689, false, (138593/250000)⟩, ⟨18, true, (469327/1000000)⟩, ⟨15, true, (384731/1000000)⟩, ⟨14, true, (469877/1000000)⟩, ⟨127, true, (113543/500000)⟩, ⟨568, true, (65939/250000)⟩, ⟨157, true, (1757/15625)⟩, ⟨168, true, (98791/500000)⟩, ⟨578, true, (182267/1000000)⟩, ⟨257, true, (36763/250000)⟩, ⟨347, true, (8311/31250)⟩, ⟨279, true, (167619/1000000)⟩, ⟨357, true, (191417/1000000)⟩, ⟨346, true, (181331/1000000)⟩, ⟨369, true, (18573/125000)⟩, ⟨69, true, (229123/1000000)⟩, ⟨356, true, (48393/250000)⟩, ⟨269, true, (83631/500000)⟩, ⟨47, true, (98797/500000)⟩, ⟨36, true, (112069/1000000)⟩, ⟨149, true, (25431/250000)⟩, ⟨79, true, (173009/1000000)⟩, ⟨129, true, (11083/100000)⟩, ⟨479, true, (2399/20000)⟩, ⟨145, true, (25141/200000)⟩, ⟨126, true, (35017/200000)⟩, ⟨29, true, (55291/500000)⟩, ⟨28, true, (50749/500000)⟩, ⟨569, true, (338257/1000000)⟩, ⟨146, true, (97019/250000)⟩, ⟨389, true, (6284/15625)⟩, ⟨245, true, (404763/1000000)⟩, ⟨78, true, (76469/200000)⟩, ⟨48, true, (35339/100000)⟩, ⟨289, true, (142559/200000)⟩, ⟨124, true, (372607/500000)⟩, ⟨89, true, (92869/125000)⟩, ⟨27, true, (13407/100000)⟩, ⟨17, true, (179283/1000000)⟩, ⟨457, true, (124931/1000000)⟩, ⟨456, true, (218763/1000000)⟩, ⟨67, true, (66607/500000)⟩, ⟨378, true, (13511/62500)⟩, ⟨16, true, (35749/200000)⟩, ⟨278, false, (614449/1000000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 37, 39, 41, 42, 43, 44, 47, 48, 52, 56, 57, 59, 61, 62, 64, 67, 68, 69, 71, 72, 76, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 62, [2, 54], ⟨489, true, (152731/1000000)⟩⟩, ⟨.polynomial 102, [12], ⟨13, true, (384731/1000000)⟩⟩, ⟨.polynomial 111, [35], ⟨134, false, (174859/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 25, 98, 31, 97, 24, 51], ⟨567, true, (108537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [79, 90, 56, 32, 46, 92, 6], ⟨468, true, (174087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 91, 57, 33, 46, 56, 85], ⟨678, true, (167131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 92, 58, 34, 36, 91, 85], ⟨679, true, (52137/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 93, 59, 35, 52, 46, 85], ⟨689, true, (75547/200000)⟩⟩]
def state34 : List Endpoint := [⟨689, true, (75547/200000)⟩, ⟨679, true, (52137/500000)⟩, ⟨678, true, (167131/1000000)⟩, ⟨468, true, (174087/1000000)⟩, ⟨567, true, (108537/1000000)⟩, ⟨134, false, (174859/200000)⟩, ⟨13, true, (384731/1000000)⟩, ⟨489, true, (152731/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [79, 23, 55, 102, 107, 48, 52], ⟨247, true, (378857/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [80, 24, 56, 103, 106, 98, 43], ⟨267, true, (52283/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [81, 25, 57, 104, 105, 59, 48], ⟨467, true, (84371/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [82, 26, 58, 105, 53, 95, 13], ⟨478, true, (87103/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 28, 104, 64, 112, 19, 103], ⟨236, true, (16317/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [21, 7, 105, 63, 106, 92, 91], ⟨169, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [82, 6, 38, 106, 82], ⟨69, false, (1268/3125)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [83, 7, 39, 107, 51, 58], ⟨268, true, (29843/250000)⟩⟩]
def state35 : List Endpoint := [⟨268, true, (29843/250000)⟩, ⟨69, false, (1268/3125)⟩, ⟨169, true, (133587/1000000)⟩, ⟨236, true, (16317/125000)⟩, ⟨478, true, (87103/500000)⟩, ⟨467, true, (84371/500000)⟩, ⟨267, true, (52283/500000)⟩, ⟨247, true, (378857/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [81, 65, 105, 106, 114, 28, 27], ⟨16, true, (46637/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [81, 99, 30, 8, 81], ⟨127, false, (202319/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [24, 7, 8, 108, 62, 31], ⟨126, true, (44501/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [82, 20, 45, 109, 110, 107, 58], ⟨368, true, (31451/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [83, 21, 46, 110, 84, 49], ⟨146, false, (605439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 53, 41, 12, 112, 109, 60], ⟨378, true, (113319/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [83, 36, 6, 111, 68, 116, 63], ⟨67, true, (138933/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [76, 17, 7, 13, 58, 53, 68], ⟨69, true, (9213/40000)⟩⟩]
def state36 : List Endpoint := [⟨69, true, (9213/40000)⟩, ⟨67, true, (138933/1000000)⟩, ⟨378, true, (113319/500000)⟩, ⟨146, false, (605439/1000000)⟩, ⟨368, true, (31451/250000)⟩, ⟨126, true, (44501/250000)⟩, ⟨127, false, (202319/500000)⟩, ⟨16, true, (46637/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [82, 16, 50, 8, 64, 108, 107], ⟨456, true, (227357/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [83, 102, 45, 29, 61, 93], ⟨78, false, (302553/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [84, 103, 46, 30, 66, 110, 109], ⟨457, true, (126079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [84, 59, 112, 46, 113, 65, 13], ⟨167, true, (17453/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [84, 105, 113, 6, 26, 38, 121], ⟨17, true, (187833/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [8, 1, 18, 111, 128, 127, 126], ⟨27, true, (67947/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 2, 19, 112, 113, 111, 67], ⟨579, true, (130673/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [36, 24, 63, 20, 75, 12, 62], ⟨127, true, (37/160)⟩⟩]
def state37 : List Endpoint := [⟨127, true, (37/160)⟩, ⟨579, true, (130673/1000000)⟩, ⟨27, true, (67947/500000)⟩, ⟨17, true, (187833/1000000)⟩, ⟨167, true, (17453/125000)⟩, ⟨457, true, (126079/1000000)⟩, ⟨78, false, (302553/500000)⟩, ⟨456, true, (227357/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨127, true, (37/160)⟩, ⟨579, true, (130673/1000000)⟩, ⟨27, true, (67947/500000)⟩, ⟨17, true, (187833/1000000)⟩, ⟨167, true, (17453/125000)⟩, ⟨457, true, (126079/1000000)⟩, ⟨78, false, (302553/500000)⟩, ⟨456, true, (227357/1000000)⟩, ⟨69, true, (9213/40000)⟩, ⟨67, true, (138933/1000000)⟩, ⟨378, true, (113319/500000)⟩, ⟨146, false, (605439/1000000)⟩, ⟨368, true, (31451/250000)⟩, ⟨126, true, (44501/250000)⟩, ⟨127, false, (202319/500000)⟩, ⟨16, true, (46637/250000)⟩, ⟨268, true, (29843/250000)⟩, ⟨69, false, (1268/3125)⟩, ⟨169, true, (133587/1000000)⟩, ⟨236, true, (16317/125000)⟩, ⟨478, true, (87103/500000)⟩, ⟨467, true, (84371/500000)⟩, ⟨267, true, (52283/500000)⟩, ⟨247, true, (378857/1000000)⟩, ⟨689, true, (75547/200000)⟩, ⟨679, true, (52137/500000)⟩, ⟨678, true, (167131/1000000)⟩, ⟨468, true, (174087/1000000)⟩, ⟨567, true, (108537/1000000)⟩, ⟨134, false, (174859/200000)⟩, ⟨489, true, (152731/1000000)⟩, ⟨234, true, (38679/250000)⟩, ⟨134, true, (34023/62500)⟩, ⟨469, false, (616233/1000000)⟩, ⟨689, false, (138593/250000)⟩, ⟨157, true, (1757/15625)⟩, ⟨168, true, (98791/500000)⟩, ⟨578, true, (182267/1000000)⟩, ⟨257, true, (36763/250000)⟩, ⟨279, true, (167619/1000000)⟩, ⟨369, true, (18573/125000)⟩, ⟨356, true, (48393/250000)⟩, ⟨269, true, (83631/500000)⟩, ⟨47, true, (98797/500000)⟩, ⟨36, true, (112069/1000000)⟩, ⟨149, true, (25431/250000)⟩, ⟨129, true, (11083/100000)⟩, ⟨479, true, (2399/20000)⟩, ⟨29, true, (55291/500000)⟩, ⟨89, true, (92869/125000)⟩, ⟨278, false, (614449/1000000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 35, 37, 41, 47, 48, 49, 50, 52, 55, 57, 58, 59, 60, 61, 63, 64, 67, 77, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [52, 77, 37, 35, 41, 83, 12], ⟨367, true, (27263/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [35, 75, 26, 27, 9, 50], ⟨79, true, (178383/1000000)⟩⟩, ⟨.polynomial 63, [11, 27], ⟨89, true, (750057/1000000)⟩⟩, ⟨.polynomial 64, [25, 7], ⟨124, true, (2347/3125)⟩⟩, ⟨.polynomial 65, [26, 29], ⟨249, true, (71569/100000)⟩⟩, ⟨.polynomial 66, [27, 30], ⟨289, true, (71569/100000)⟩⟩, ⟨.polynomial 67, [50, 15, 5], ⟨37, true, (180027/500000)⟩⟩, ⟨.polynomial 69, [99, 96, 34], ⟨48, true, (360087/1000000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (360087/1000000)⟩, ⟨37, true, (180027/500000)⟩, ⟨289, true, (71569/100000)⟩, ⟨249, true, (71569/100000)⟩, ⟨124, true, (2347/3125)⟩, ⟨89, true, (750057/1000000)⟩, ⟨79, true, (178383/1000000)⟩, ⟨367, true, (27263/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 70, [51, 6, 55], ⟨49, true, (495927/1000000)⟩⟩, ⟨.polynomial 71, [18, 98, 35], ⟨78, true, (49883/125000)⟩⟩, ⟨.polynomial 72, [75, 99, 18], ⟨689, false, (55317/100000)⟩⟩, ⟨.polynomial 74, [30, 33, 10], ⟨237, true, (172077/500000)⟩⟩, ⟨.polynomial 75, [31, 54, 52], ⟨239, true, (223191/500000)⟩⟩, ⟨.polynomial 0, [100, 99, 20], ⟨245, true, (413357/1000000)⟩⟩, ⟨.polynomial 76, [75, 14, 93], ⟨247, false, (110449/200000)⟩⟩, ⟨.polynomial 77, [53, 54, 16], ⟨259, true, (13917/31250)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (13917/31250)⟩, ⟨247, false, (110449/200000)⟩, ⟨245, true, (413357/1000000)⟩, ⟨239, true, (223191/500000)⟩, ⟨237, true, (172077/500000)⟩, ⟨689, false, (55317/100000)⟩, ⟨78, true, (49883/125000)⟩, ⟨49, true, (495927/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 78, [29, 32, 52], ⟨128, true, (247479/500000)⟩⟩, ⟨.polynomial 79, [39, 33, 43], ⟨278, true, (391069/1000000)⟩⟩, ⟨.polynomial 80, [28, 100, 92], ⟨389, true, (206319/500000)⟩⟩, ⟨.polynomial 103, [98, 40, 23], ⟨146, true, (200683/500000)⟩⟩, ⟨.polynomial 81, [99, 40, 97], ⟨148, true, (180103/500000)⟩⟩, ⟨.polynomial 82, [42, 68, 46], ⟨469, true, (196483/500000)⟩⟩, ⟨.polynomial 83, [57, 50, 26], ⟨156, true, (360609/1000000)⟩⟩, ⟨.polynomial 84, [51, 24, 48], ⟨569, true, (85871/250000)⟩⟩]
def state40 : List Endpoint := [⟨569, true, (85871/250000)⟩, ⟨156, true, (360609/1000000)⟩, ⟨469, true, (196483/500000)⟩, ⟨148, true, (180103/500000)⟩, ⟨146, true, (200683/500000)⟩, ⟨389, true, (206319/500000)⟩, ⟨278, true, (391069/1000000)⟩, ⟨128, true, (247479/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 1, [121, 18, 72, 112, 87], ⟨28, true, (102051/1000000)⟩⟩, ⟨.polynomial 2, [121, 71, 120, 20, 86], ⟨29, true, (6951/62500)⟩⟩, ⟨.polynomial 85, [22, 48, 113, 26, 11], ⟨126, true, (3623/20000)⟩⟩, ⟨.polynomial 7, [58, 6, 23, 112, 56], ⟨248, true, (143631/1000000)⟩⟩, ⟨.polynomial 104, [14, 73, 24, 108, 88], ⟨145, true, (63831/500000)⟩⟩, ⟨.polynomial 112, [25, 107, 75, 0, 88], ⟨149, true, (51211/500000)⟩⟩, ⟨.polynomial 113, [124, 54, 119, 72, 47], ⟨268, true, (124913/1000000)⟩⟩, ⟨.polynomial 86, [123, 55, 120, 9, 48], ⟨468, true, (44161/250000)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (44161/250000)⟩, ⟨268, true, (124913/1000000)⟩, ⟨149, true, (51211/500000)⟩, ⟨145, true, (63831/500000)⟩, ⟨248, true, (143631/1000000)⟩, ⟨126, true, (3623/20000)⟩, ⟨29, true, (6951/62500)⟩, ⟨28, true, (102051/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 11, [55, 109, 14, 111, 46], ⟨478, true, (35391/200000)⟩⟩, ⟨.polynomial 105, [56, 109, 72, 112, 47], ⟨479, true, (125599/1000000)⟩⟩, ⟨.polynomial 12, [9, 15, 31, 122, 89], ⟨38, true, (31907/250000)⟩⟩, ⟨.polynomial 15, [9, 110, 125, 29, 100], ⟨129, true, (111339/1000000)⟩⟩, ⟨.polynomial 106, [44, 110, 33, 61, 25], ⟨79, true, (18011/100000)⟩⟩, ⟨.polynomial 88, [125, 45, 18, 131, 24, 126, 92], ⟨36, true, (1806/15625)⟩⟩, ⟨.polynomial 25, [24, 1, 118, 40, 33, 129, 95], ⟨47, true, (204049/1000000)⟩⟩, ⟨.polynomial 89, [25, 36, 119, 14, 23, 31, 99], ⟨58, true, (136879/250000)⟩⟩]
def state42 : List Endpoint := [⟨58, true, (136879/250000)⟩, ⟨47, true, (204049/1000000)⟩, ⟨36, true, (1806/15625)⟩, ⟨79, true, (18011/100000)⟩, ⟨129, true, (111339/1000000)⟩, ⟨38, true, (31907/250000)⟩, ⟨479, true, (125599/1000000)⟩, ⟨478, true, (35391/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨58, true, (136879/250000)⟩, ⟨47, true, (204049/1000000)⟩, ⟨36, true, (1806/15625)⟩, ⟨79, true, (18011/100000)⟩, ⟨129, true, (111339/1000000)⟩, ⟨38, true, (31907/250000)⟩, ⟨479, true, (125599/1000000)⟩, ⟨478, true, (35391/200000)⟩, ⟨468, true, (44161/250000)⟩, ⟨268, true, (124913/1000000)⟩, ⟨149, true, (51211/500000)⟩, ⟨145, true, (63831/500000)⟩, ⟨248, true, (143631/1000000)⟩, ⟨126, true, (3623/20000)⟩, ⟨29, true, (6951/62500)⟩, ⟨28, true, (102051/1000000)⟩, ⟨569, true, (85871/250000)⟩, ⟨156, true, (360609/1000000)⟩, ⟨148, true, (180103/500000)⟩, ⟨146, true, (200683/500000)⟩, ⟨389, true, (206319/500000)⟩, ⟨128, true, (247479/500000)⟩, ⟨259, true, (13917/31250)⟩, ⟨245, true, (413357/1000000)⟩, ⟨239, true, (223191/500000)⟩, ⟨237, true, (172077/500000)⟩, ⟨78, true, (49883/125000)⟩, ⟨49, true, (495927/1000000)⟩, ⟨48, true, (360087/1000000)⟩, ⟨37, true, (180027/500000)⟩, ⟨289, true, (71569/100000)⟩, ⟨124, true, (2347/3125)⟩, ⟨89, true, (750057/1000000)⟩, ⟨127, true, (37/160)⟩, ⟨579, true, (130673/1000000)⟩, ⟨27, true, (67947/500000)⟩, ⟨17, true, (187833/1000000)⟩, ⟨457, true, (126079/1000000)⟩, ⟨78, false, (302553/500000)⟩, ⟨456, true, (227357/1000000)⟩, ⟨67, true, (138933/1000000)⟩, ⟨378, true, (113319/500000)⟩, ⟨146, false, (605439/1000000)⟩, ⟨368, true, (31451/250000)⟩, ⟨16, true, (46637/250000)⟩, ⟨169, true, (133587/1000000)⟩, ⟨236, true, (16317/125000)⟩, ⟨467, true, (84371/500000)⟩, ⟨267, true, (52283/500000)⟩, ⟨247, true, (378857/1000000)⟩, ⟨689, true, (75547/200000)⟩, ⟨679, true, (52137/500000)⟩, ⟨678, true, (167131/1000000)⟩, ⟨489, true, (152731/1000000)⟩, ⟨134, true, (34023/62500)⟩, ⟨469, false, (616233/1000000)⟩, ⟨157, true, (1757/15625)⟩, ⟨279, true, (167619/1000000)⟩, ⟨278, false, (614449/1000000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 40, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 55, 58, 59, 61, 62, 63, 64, 65, 66, 70, 72, 73, 75, 79, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 90, [48, 32, 51, 15, 57, 97, 38], ⟨269, true, (172961/1000000)⟩⟩, ⟨.polynomial 91, [93, 98, 18, 6, 92, 1, 75], ⟨356, true, (99517/500000)⟩⟩, ⟨.polynomial 93, [99, 59, 52, 37, 34, 50, 60], ⟨69, true, (118277/500000)⟩⟩, ⟨.polynomial 32, [86, 5, 35, 94, 101, 46, 77], ⟨369, true, (75501/500000)⟩⟩, ⟨.polynomial 94, [35, 47, 22, 50, 16, 95, 68], ⟨346, true, (46539/250000)⟩⟩, ⟨.polynomial 33, [26, 95, 88, 30, 9, 46, 68], ⟨137, true, (38171/200000)⟩⟩, ⟨.polynomial 34, [107, 93, 105, 60, 35, 17, 84], ⟨357, true, (199291/1000000)⟩⟩, ⟨.polynomial 95, [55, 17, 58, 38, 6, 94, 49], ⟨279, true, (21701/125000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (21701/125000)⟩, ⟨357, true, (199291/1000000)⟩, ⟨137, true, (38171/200000)⟩, ⟨346, true, (46539/250000)⟩, ⟨369, true, (75501/500000)⟩, ⟨69, true, (118277/500000)⟩, ⟨356, true, (99517/500000)⟩, ⟨269, true, (172961/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 96, [104, 14, 28, 57, 32, 15, 71], ⟨347, true, (56361/200000)⟩⟩, ⟨.polynomial 97, [113, 25, 36, 103, 23, 48, 77], ⟨56, true, (47701/250000)⟩⟩, ⟨.polynomial 35, [114, 66, 41, 109, 113, 47, 88], ⟨257, true, (29999/200000)⟩⟩, ⟨.polynomial 36, [39, 45, 64, 110, 43, 48, 88], ⟨578, true, (1871/10000)⟩⟩, ⟨.polynomial 37, [108, 57, 32, 25, 42, 103, 83], ⟨168, true, (102081/500000)⟩⟩, ⟨.polynomial 98, [36, 97, 101, 46, 35, 100, 81], ⟨157, true, (1807/15625)⟩⟩, ⟨.polynomial 99, [37, 64, 102, 23, 36, 22, 82], ⟨568, true, (140573/500000)⟩⟩, ⟨.polynomial 40, [46, 66, 102, 14, 64, 60, 70], ⟨127, true, (58829/250000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (58829/250000)⟩, ⟨568, true, (140573/500000)⟩, ⟨157, true, (1807/15625)⟩, ⟨168, true, (102081/500000)⟩, ⟨578, true, (1871/10000)⟩, ⟨257, true, (29999/200000)⟩, ⟨56, true, (47701/250000)⟩, ⟨347, true, (56361/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 44, [17, 52, 103], ⟨14, true, (242441/500000)⟩⟩, ⟨.polynomial 45, [117, 114, 25], ⟨48, true, (90661/250000)⟩⟩, ⟨.polynomial 46, [117, 54, 4], ⟨15, true, (396481/1000000)⟩⟩, ⟨.polynomial 114, [9, 116, 4], ⟨58, true, (11299/20000)⟩⟩, ⟨.polynomial 48, [64, 117, 7], ⟨18, true, (48371/100000)⟩⟩, ⟨.polynomial 107, [118, 18, 94], ⟨689, false, (546941/1000000)⟩⟩, ⟨.polynomial 108, [25, 95, 104], ⟨78, false, (120677/200000)⟩⟩, ⟨.polynomial 100, [92, 7, 110], ⟨247, false, (548179/1000000)⟩⟩]
def state45 : List Endpoint := [⟨247, false, (548179/1000000)⟩, ⟨78, false, (120677/200000)⟩, ⟨689, false, (546941/1000000)⟩, ⟨18, true, (48371/100000)⟩, ⟨58, true, (11299/20000)⟩, ⟨15, true, (396481/1000000)⟩, ⟨48, true, (90661/250000)⟩, ⟨14, true, (242441/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 109, [119, 92, 23], ⟨469, false, (305267/500000)⟩⟩, ⟨.polynomial 53, [73, 34, 77], ⟨278, true, (39661/100000)⟩⟩, ⟨.polynomial 54, [18, 89, 108], ⟨278, false, (609887/1000000)⟩⟩, ⟨.polynomial 101, [18, 21, 114], ⟨134, true, (28283/50000)⟩⟩, ⟨.polynomial 58, [115, 35, 113], ⟨148, true, (72591/200000)⟩⟩, ⟨.polynomial 59, [76, 35, 80], ⟨469, true, (79723/200000)⟩⟩, ⟨.polynomial 110, [55, 6], ⟨234, true, (159737/1000000)⟩⟩, ⟨.polynomial 62, [2, 90], ⟨489, true, (31279/200000)⟩⟩]
def state46 : List Endpoint := [⟨489, true, (31279/200000)⟩, ⟨234, true, (159737/1000000)⟩, ⟨469, true, (79723/200000)⟩, ⟨148, true, (72591/200000)⟩, ⟨134, true, (28283/50000)⟩, ⟨278, false, (609887/1000000)⟩, ⟨278, true, (39661/100000)⟩, ⟨469, false, (305267/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨489, true, (31279/200000)⟩, ⟨234, true, (159737/1000000)⟩, ⟨469, true, (79723/200000)⟩, ⟨148, true, (72591/200000)⟩, ⟨134, true, (28283/50000)⟩, ⟨278, false, (609887/1000000)⟩, ⟨278, true, (39661/100000)⟩, ⟨469, false, (305267/500000)⟩, ⟨247, false, (548179/1000000)⟩, ⟨78, false, (120677/200000)⟩, ⟨689, false, (546941/1000000)⟩, ⟨18, true, (48371/100000)⟩, ⟨58, true, (11299/20000)⟩, ⟨15, true, (396481/1000000)⟩, ⟨48, true, (90661/250000)⟩, ⟨14, true, (242441/500000)⟩, ⟨127, true, (58829/250000)⟩, ⟨568, true, (140573/500000)⟩, ⟨157, true, (1807/15625)⟩, ⟨168, true, (102081/500000)⟩, ⟨578, true, (1871/10000)⟩, ⟨257, true, (29999/200000)⟩, ⟨347, true, (56361/200000)⟩, ⟨279, true, (21701/125000)⟩, ⟨357, true, (199291/1000000)⟩, ⟨346, true, (46539/250000)⟩, ⟨369, true, (75501/500000)⟩, ⟨69, true, (118277/500000)⟩, ⟨356, true, (99517/500000)⟩, ⟨269, true, (172961/1000000)⟩, ⟨47, true, (204049/1000000)⟩, ⟨36, true, (1806/15625)⟩, ⟨79, true, (18011/100000)⟩, ⟨129, true, (111339/1000000)⟩, ⟨38, true, (31907/250000)⟩, ⟨479, true, (125599/1000000)⟩, ⟨268, true, (124913/1000000)⟩, ⟨149, true, (51211/500000)⟩, ⟨145, true, (63831/500000)⟩, ⟨126, true, (3623/20000)⟩, ⟨29, true, (6951/62500)⟩, ⟨569, true, (85871/250000)⟩, ⟨146, true, (200683/500000)⟩, ⟨389, true, (206319/500000)⟩, ⟨245, true, (413357/1000000)⟩, ⟨237, true, (172077/500000)⟩, ⟨78, true, (49883/125000)⟩, ⟨124, true, (2347/3125)⟩, ⟨89, true, (750057/1000000)⟩, ⟨27, true, (67947/500000)⟩, ⟨17, true, (187833/1000000)⟩, ⟨457, true, (126079/1000000)⟩, ⟨456, true, (227357/1000000)⟩, ⟨67, true, (138933/1000000)⟩, ⟨378, true, (113319/500000)⟩, ⟨16, true, (46637/250000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 41, 42, 43, 45, 46, 48, 51, 52, 55, 57, 58, 63, 64, 67, 68, 69, 71, 72, 73, 76, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 102, [13], ⟨13, true, (396481/1000000)⟩⟩, ⟨.polynomial 111, [39], ⟨134, false, (436169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [80, 27, 99, 33, 98, 26, 53], ⟨567, true, (109729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 91, 58, 34, 17, 93, 6], ⟨468, true, (178273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 92, 59, 35, 50, 58, 86], ⟨678, true, (173901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [82, 93, 60, 36, 37, 92, 86], ⟨679, true, (52637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 94, 61, 37, 54, 49, 86], ⟨689, true, (7663/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [80, 25, 57, 103, 108, 51, 54], ⟨247, true, (383753/1000000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (383753/1000000)⟩, ⟨689, true, (7663/20000)⟩, ⟨679, true, (52637/500000)⟩, ⟨678, true, (173901/1000000)⟩, ⟨468, true, (178273/1000000)⟩, ⟨567, true, (109729/1000000)⟩, ⟨134, false, (436169/500000)⟩, ⟨13, true, (396481/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [81, 26, 58, 104, 107, 99, 47], ⟨267, true, (105421/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [82, 27, 59, 105, 106, 61, 51], ⟨467, true, (17469/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [83, 28, 60, 106, 24, 96, 13], ⟨478, true, (11143/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [20, 6, 105, 64, 113, 56, 104], ⟨236, true, (13171/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [21, 7, 106, 65, 107, 93, 92], ⟨169, true, (135827/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [83, 6, 40, 107, 83], ⟨69, false, (80069/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [81, 66, 105, 106, 114, 29, 27], ⟨16, true, (190291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [81, 99, 31, 7, 81], ⟨127, false, (199871/500000)⟩⟩]
def state48 : List Endpoint := [⟨127, false, (199871/500000)⟩, ⟨16, true, (190291/1000000)⟩, ⟨69, false, (80069/200000)⟩, ⟨169, true, (135827/1000000)⟩, ⟨236, true, (13171/100000)⟩, ⟨478, true, (11143/62500)⟩, ⟨467, true, (17469/100000)⟩, ⟨267, true, (105421/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [24, 6, 7, 108, 63, 32], ⟨126, true, (36871/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [82, 19, 46, 109, 110, 107, 60], ⟨368, true, (25383/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [83, 20, 47, 110, 84, 55], ⟨146, false, (299833/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 54, 42, 11, 112, 109, 62], ⟨378, true, (116473/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [83, 37, 56, 111, 69, 116, 66], ⟨67, true, (142319/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [81, 14, 50, 57, 65, 107, 106], ⟨456, true, (2913/12500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [82, 101, 45, 28, 66, 108, 107], ⟨457, true, (126991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [82, 58, 110, 45, 111, 65, 10], ⟨167, true, (71343/500000)⟩⟩]
def state49 : List Endpoint := [⟨167, true, (71343/500000)⟩, ⟨457, true, (126991/1000000)⟩, ⟨456, true, (2913/12500)⟩, ⟨67, true, (142319/1000000)⟩, ⟨378, true, (116473/500000)⟩, ⟨146, false, (299833/500000)⟩, ⟨368, true, (25383/200000)⟩, ⟨126, true, (36871/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [82, 103, 111, 4, 23, 35, 119], ⟨17, true, (191543/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 1, 15, 109, 126, 125, 124], ⟨27, true, (137257/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 2, 16, 110, 111, 109, 67], ⟨579, true, (65923/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [34, 21, 62, 17, 74, 10, 60], ⟨127, true, (236663/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [85, 110, 48, 46, 56, 116, 10], ⟨367, true, (21993/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [39, 108, 23, 24, 56, 77], ⟨79, true, (11537/62500)⟩⟩, ⟨.polynomial 63, [9, 24], ⟨89, true, (754443/1000000)⟩⟩, ⟨.polynomial 64, [22, 7], ⟨124, true, (754957/1000000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (754957/1000000)⟩, ⟨89, true, (754443/1000000)⟩, ⟨79, true, (11537/62500)⟩, ⟨367, true, (21993/200000)⟩, ⟨127, true, (236663/1000000)⟩, ⟨579, true, (65923/500000)⟩, ⟨27, true, (137257/1000000)⟩, ⟨17, true, (191543/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨124, true, (754957/1000000)⟩, ⟨89, true, (754443/1000000)⟩, ⟨79, true, (11537/62500)⟩, ⟨367, true, (21993/200000)⟩, ⟨127, true, (236663/1000000)⟩, ⟨579, true, (65923/500000)⟩, ⟨27, true, (137257/1000000)⟩, ⟨17, true, (191543/1000000)⟩, ⟨167, true, (71343/500000)⟩, ⟨457, true, (126991/1000000)⟩, ⟨456, true, (2913/12500)⟩, ⟨67, true, (142319/1000000)⟩, ⟨378, true, (116473/500000)⟩, ⟨368, true, (25383/200000)⟩, ⟨126, true, (36871/200000)⟩, ⟨127, false, (199871/500000)⟩, ⟨16, true, (190291/1000000)⟩, ⟨69, false, (80069/200000)⟩, ⟨169, true, (135827/1000000)⟩, ⟨236, true, (13171/100000)⟩, ⟨478, true, (11143/62500)⟩, ⟨467, true, (17469/100000)⟩, ⟨267, true, (105421/1000000)⟩, ⟨247, true, (383753/1000000)⟩, ⟨689, true, (7663/20000)⟩, ⟨679, true, (52637/500000)⟩, ⟨678, true, (173901/1000000)⟩, ⟨468, true, (178273/1000000)⟩, ⟨567, true, (109729/1000000)⟩, ⟨134, false, (436169/500000)⟩, ⟨489, true, (31279/200000)⟩, ⟨234, true, (159737/1000000)⟩, ⟨134, true, (28283/50000)⟩, ⟨278, false, (609887/1000000)⟩, ⟨469, false, (305267/500000)⟩, ⟨689, false, (546941/1000000)⟩, ⟨58, true, (11299/20000)⟩, ⟨157, true, (1807/15625)⟩, ⟨168, true, (102081/500000)⟩, ⟨257, true, (29999/200000)⟩, ⟨279, true, (21701/125000)⟩, ⟨369, true, (75501/500000)⟩, ⟨69, true, (118277/500000)⟩, ⟨269, true, (172961/1000000)⟩, ⟨47, true, (204049/1000000)⟩, ⟨36, true, (1806/15625)⟩, ⟨129, true, (111339/1000000)⟩, ⟨38, true, (31907/250000)⟩, ⟨479, true, (125599/1000000)⟩, ⟨268, true, (124913/1000000)⟩, ⟨149, true, (51211/500000)⟩, ⟨29, true, (6951/62500)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 36, 37, 39, 42, 44, 50, 51, 53, 55, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 72, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 65, [22, 25], ⟨249, true, (143509/200000)⟩⟩, ⟨.polynomial 66, [23, 26], ⟨289, true, (143509/200000)⟩⟩, ⟨.polynomial 67, [47, 13, 5], ⟨37, true, (91967/250000)⟩⟩, ⟨.polynomial 69, [96, 93, 30], ⟨48, true, (364273/1000000)⟩⟩, ⟨.polynomial 70, [48, 6, 52], ⟨49, true, (1607/3125)⟩⟩, ⟨.polynomial 71, [16, 95, 31], ⟨78, true, (20461/50000)⟩⟩, ⟨.polynomial 115, [72, 8, 81], ⟨78, false, (598903/1000000)⟩⟩, ⟨.polynomial 74, [26, 29, 10], ⟨237, true, (43387/125000)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (43387/125000)⟩, ⟨78, false, (598903/1000000)⟩, ⟨78, true, (20461/50000)⟩, ⟨49, true, (1607/3125)⟩, ⟨48, true, (364273/1000000)⟩, ⟨37, true, (91967/250000)⟩, ⟨289, true, (143509/200000)⟩, ⟨249, true, (143509/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 75, [27, 51, 49], ⟨239, true, (455673/1000000)⟩⟩, ⟨.polynomial 0, [97, 96, 19], ⟨245, true, (2619/6250)⟩⟩, ⟨.polynomial 116, [72, 98, 24], ⟨146, false, (29957/50000)⟩⟩, ⟨.polynomial 76, [73, 15, 91], ⟨247, false, (34177/62500)⟩⟩, ⟨.polynomial 77, [51, 52, 17], ⟨259, true, (455449/1000000)⟩⟩, ⟨.polynomial 78, [27, 62, 51], ⟨128, true, (51343/100000)⟩⟩, ⟨.polynomial 79, [36, 63, 40], ⟨278, true, (80847/200000)⟩⟩, ⟨.polynomial 80, [27, 98, 90], ⟨389, true, (209473/500000)⟩⟩]
def state52 : List Endpoint := [⟨389, true, (209473/500000)⟩, ⟨278, true, (80847/200000)⟩, ⟨128, true, (51343/100000)⟩, ⟨259, true, (455449/1000000)⟩, ⟨247, false, (34177/62500)⟩, ⟨146, false, (29957/50000)⟩, ⟨245, true, (2619/6250)⟩, ⟨239, true, (455673/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 103, [96, 37, 24], ⟨146, true, (51297/125000)⟩⟩, ⟨.polynomial 81, [97, 37, 95], ⟨148, true, (5692/15625)⟩⟩, ⟨.polynomial 82, [39, 66, 43], ⟨469, true, (405563/1000000)⟩⟩, ⟨.polynomial 83, [56, 47, 27], ⟨156, true, (368063/1000000)⟩⟩, ⟨.polynomial 84, [48, 25, 45], ⟨569, true, (346849/1000000)⟩⟩, ⟨.polynomial 117, [119, 22, 72, 68, 93], ⟨28, true, (25667/250000)⟩⟩, ⟨.polynomial 2, [119, 68, 118, 21, 84], ⟨29, true, (4463/40000)⟩⟩, ⟨.polynomial 85, [23, 45, 111, 27, 11], ⟨126, true, (185793/1000000)⟩⟩]
def state53 : List Endpoint := [⟨126, true, (185793/1000000)⟩, ⟨29, true, (4463/40000)⟩, ⟨28, true, (25667/250000)⟩, ⟨569, true, (346849/1000000)⟩, ⟨156, true, (368063/1000000)⟩, ⟨469, true, (405563/1000000)⟩, ⟨148, true, (5692/15625)⟩, ⟨146, true, (51297/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 7, [55, 6, 24, 110, 53], ⟨248, true, (18399/125000)⟩⟩, ⟨.polynomial 104, [15, 75, 25, 106, 86], ⟨145, true, (12907/100000)⟩⟩, ⟨.polynomial 112, [26, 105, 72, 0, 86], ⟨149, true, (103137/1000000)⟩⟩, ⟨.polynomial 113, [122, 51, 117, 70, 44], ⟨268, true, (4037/31250)⟩⟩, ⟨.polynomial 86, [121, 52, 118, 9, 45], ⟨468, true, (183217/1000000)⟩⟩, ⟨.polynomial 11, [52, 107, 14, 109, 44], ⟨478, true, (7333/40000)⟩⟩, ⟨.polynomial 105, [53, 107, 70, 110, 45], ⟨479, true, (12967/100000)⟩⟩, ⟨.polynomial 12, [9, 15, 32, 120, 87], ⟨38, true, (129123/1000000)⟩⟩]
def state54 : List Endpoint := [⟨38, true, (129123/1000000)⟩, ⟨479, true, (12967/100000)⟩, ⟨478, true, (7333/40000)⟩, ⟨468, true, (183217/1000000)⟩, ⟨268, true, (4037/31250)⟩, ⟨149, true, (103137/1000000)⟩, ⟨145, true, (12907/100000)⟩, ⟨248, true, (18399/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 15, [9, 108, 123, 30, 98], ⟨129, true, (2233/20000)⟩⟩, ⟨.polynomial 106, [75, 108, 34, 58, 68], ⟨79, true, (46359/250000)⟩⟩, ⟨.polynomial 88, [123, 76, 18, 129, 25, 124, 90], ⟨36, true, (1179/10000)⟩⟩, ⟨.polynomial 25, [25, 1, 116, 41, 34, 127, 93], ⟨47, true, (20877/100000)⟩⟩, ⟨.polynomial 90, [58, 37, 61, 14, 76, 126, 29], ⟨269, true, (35561/200000)⟩⟩, ⟨.polynomial 91, [122, 127, 17, 5, 121, 73, 104], ⟨356, true, (101591/500000)⟩⟩, ⟨.polynomial 93, [128, 78, 62, 44, 39, 60, 71], ⟨69, true, (24311/100000)⟩⟩, ⟨.polynomial 32, [115, 4, 40, 123, 130, 52, 106], ⟨369, true, (152539/1000000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (152539/1000000)⟩, ⟨69, true, (24311/100000)⟩, ⟨356, true, (101591/500000)⟩, ⟨269, true, (35561/200000)⟩, ⟨47, true, (20877/100000)⟩, ⟨36, true, (1179/10000)⟩, ⟨79, true, (46359/250000)⟩, ⟨129, true, (2233/20000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨369, true, (152539/1000000)⟩, ⟨69, true, (24311/100000)⟩, ⟨356, true, (101591/500000)⟩, ⟨269, true, (35561/200000)⟩, ⟨47, true, (20877/100000)⟩, ⟨36, true, (1179/10000)⟩, ⟨79, true, (46359/250000)⟩, ⟨129, true, (2233/20000)⟩, ⟨38, true, (129123/1000000)⟩, ⟨479, true, (12967/100000)⟩, ⟨478, true, (7333/40000)⟩, ⟨468, true, (183217/1000000)⟩, ⟨268, true, (4037/31250)⟩, ⟨149, true, (103137/1000000)⟩, ⟨145, true, (12907/100000)⟩, ⟨248, true, (18399/125000)⟩, ⟨126, true, (185793/1000000)⟩, ⟨29, true, (4463/40000)⟩, ⟨569, true, (346849/1000000)⟩, ⟨148, true, (5692/15625)⟩, ⟨146, true, (51297/125000)⟩, ⟨389, true, (209473/500000)⟩, ⟨128, true, (51343/100000)⟩, ⟨259, true, (455449/1000000)⟩, ⟨146, false, (29957/50000)⟩, ⟨245, true, (2619/6250)⟩, ⟨239, true, (455673/1000000)⟩, ⟨237, true, (43387/125000)⟩, ⟨78, true, (20461/50000)⟩, ⟨49, true, (1607/3125)⟩, ⟨48, true, (364273/1000000)⟩, ⟨37, true, (91967/250000)⟩, ⟨289, true, (143509/200000)⟩, ⟨124, true, (754957/1000000)⟩, ⟨89, true, (754443/1000000)⟩, ⟨127, true, (236663/1000000)⟩, ⟨579, true, (65923/500000)⟩, ⟨27, true, (137257/1000000)⟩, ⟨17, true, (191543/1000000)⟩, ⟨457, true, (126991/1000000)⟩, ⟨456, true, (2913/12500)⟩, ⟨67, true, (142319/1000000)⟩, ⟨378, true, (116473/500000)⟩, ⟨368, true, (25383/200000)⟩, ⟨16, true, (190291/1000000)⟩, ⟨169, true, (135827/1000000)⟩, ⟨236, true, (13171/100000)⟩, ⟨467, true, (17469/100000)⟩, ⟨267, true, (105421/1000000)⟩, ⟨247, true, (383753/1000000)⟩, ⟨689, true, (7663/20000)⟩, ⟨679, true, (52637/500000)⟩, ⟨678, true, (173901/1000000)⟩, ⟨489, true, (31279/200000)⟩, ⟨134, true, (28283/50000)⟩, ⟨469, false, (305267/500000)⟩, ⟨157, true, (1807/15625)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 44, 45, 46, 47, 49, 50, 51, 52, 53, 56, 58, 59, 61, 62, 63, 64, 65, 66, 70, 72, 74, 77, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 94, [33, 43, 19, 46, 15, 89, 62], ⟨346, true, (189309/1000000)⟩⟩, ⟨.polynomial 33, [23, 89, 82, 28, 8, 43, 62], ⟨137, true, (38927/200000)⟩⟩, ⟨.polynomial 34, [101, 87, 99, 56, 33, 16, 78], ⟨357, true, (203933/1000000)⟩⟩, ⟨.polynomial 95, [51, 16, 54, 36, 6, 88, 27], ⟨279, true, (178399/1000000)⟩⟩, ⟨.polynomial 96, [98, 13, 25, 53, 30, 14, 65], ⟨347, true, (292491/1000000)⟩⟩, ⟨.polynomial 97, [107, 23, 34, 97, 22, 45, 71], ⟨56, true, (38927/200000)⟩⟩, ⟨.polynomial 35, [108, 62, 39, 103, 107, 45, 82], ⟨257, true, (151777/1000000)⟩⟩, ⟨.polynomial 36, [37, 43, 60, 104, 41, 46, 82], ⟨578, true, (190169/1000000)⟩⟩]
def state56 : List Endpoint := [⟨578, true, (190169/1000000)⟩, ⟨257, true, (151777/1000000)⟩, ⟨56, true, (38927/200000)⟩, ⟨347, true, (292491/1000000)⟩, ⟨279, true, (178399/1000000)⟩, ⟨357, true, (203933/1000000)⟩, ⟨137, true, (38927/200000)⟩, ⟨346, true, (189309/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 37, [102, 53, 29, 24, 40, 97, 77], ⟨168, true, (208769/1000000)⟩⟩, ⟨.polynomial 98, [34, 91, 95, 44, 32, 94, 75], ⟨157, true, (58949/500000)⟩⟩, ⟨.polynomial 99, [35, 60, 96, 22, 33, 21, 76], ⟨568, true, (29209/100000)⟩⟩, ⟨.polynomial 40, [44, 62, 96, 14, 60, 56, 66], ⟨127, true, (48527/200000)⟩⟩, ⟨.polynomial 44, [16, 50, 97], ⟨14, true, (493313/1000000)⟩⟩, ⟨.polynomial 45, [111, 108, 24], ⟨48, true, (369217/1000000)⟩⟩, ⟨.polynomial 46, [111, 52, 4], ⟨15, true, (402441/1000000)⟩⟩, ⟨.polynomial 114, [9, 110, 4], ⟨58, true, (23189/40000)⟩⟩]
def state57 : List Endpoint := [⟨58, true, (23189/40000)⟩, ⟨15, true, (402441/1000000)⟩, ⟨48, true, (369217/1000000)⟩, ⟨14, true, (493313/1000000)⟩, ⟨127, true, (48527/200000)⟩, ⟨568, true, (29209/100000)⟩, ⟨157, true, (58949/500000)⟩, ⟨168, true, (208769/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 48, [60, 111, 7], ⟨18, true, (24603/50000)⟩⟩, ⟨.polynomial 107, [112, 18, 88], ⟨689, false, (108077/200000)⟩⟩, ⟨.polynomial 108, [24, 89, 98], ⟨78, false, (598059/1000000)⟩⟩, ⟨.polynomial 100, [86, 7, 104], ⟨247, false, (27043/50000)⟩⟩, ⟨.polynomial 109, [113, 86, 23], ⟨469, false, (60569/100000)⟩⟩, ⟨.polynomial 53, [69, 33, 73], ⟨278, true, (204253/500000)⟩⟩, ⟨.polynomial 54, [18, 83, 102], ⟨278, false, (75637/125000)⟩⟩, ⟨.polynomial 101, [18, 21, 108], ⟨134, true, (290063/500000)⟩⟩]
def state58 : List Endpoint := [⟨134, true, (290063/500000)⟩, ⟨278, false, (75637/125000)⟩, ⟨278, true, (204253/500000)⟩, ⟨469, false, (60569/100000)⟩, ⟨247, false, (27043/50000)⟩, ⟨78, false, (598059/1000000)⟩, ⟨689, false, (108077/200000)⟩, ⟨18, true, (24603/50000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 58, [109, 34, 107], ⟨148, true, (14773/40000)⟩⟩, ⟨.polynomial 59, [72, 34, 76], ⟨469, true, (204817/500000)⟩⟩, ⟨.polynomial 110, [53, 6], ⟨234, true, (81793/500000)⟩⟩, ⟨.polynomial 62, [2, 84], ⟨489, true, (7957/50000)⟩⟩, ⟨.polynomial 102, [13], ⟨13, true, (402441/1000000)⟩⟩, ⟨.polynomial 111, [43], ⟨134, false, (87093/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [109, 29, 128, 35, 127, 27, 69], ⟨567, true, (110481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [109, 120, 75, 36, 59, 73, 114], ⟨678, true, (44477/250000)⟩⟩]
def state59 : List Endpoint := [⟨678, true, (44477/250000)⟩, ⟨567, true, (110481/1000000)⟩, ⟨134, false, (87093/100000)⟩, ⟨13, true, (402441/1000000)⟩, ⟨489, true, (7957/50000)⟩, ⟨234, true, (81793/500000)⟩, ⟨469, true, (204817/500000)⟩, ⟨148, true, (14773/40000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨678, true, (44477/250000)⟩, ⟨567, true, (110481/1000000)⟩, ⟨134, false, (87093/100000)⟩, ⟨13, true, (402441/1000000)⟩, ⟨489, true, (7957/50000)⟩, ⟨234, true, (81793/500000)⟩, ⟨469, true, (204817/500000)⟩, ⟨148, true, (14773/40000)⟩, ⟨134, true, (290063/500000)⟩, ⟨278, false, (75637/125000)⟩, ⟨278, true, (204253/500000)⟩, ⟨469, false, (60569/100000)⟩, ⟨247, false, (27043/50000)⟩, ⟨78, false, (598059/1000000)⟩, ⟨689, false, (108077/200000)⟩, ⟨18, true, (24603/50000)⟩, ⟨58, true, (23189/40000)⟩, ⟨15, true, (402441/1000000)⟩, ⟨48, true, (369217/1000000)⟩, ⟨14, true, (493313/1000000)⟩, ⟨127, true, (48527/200000)⟩, ⟨568, true, (29209/100000)⟩, ⟨157, true, (58949/500000)⟩, ⟨168, true, (208769/1000000)⟩, ⟨578, true, (190169/1000000)⟩, ⟨257, true, (151777/1000000)⟩, ⟨347, true, (292491/1000000)⟩, ⟨279, true, (178399/1000000)⟩, ⟨369, true, (152539/1000000)⟩, ⟨69, true, (24311/100000)⟩, ⟨356, true, (101591/500000)⟩, ⟨269, true, (35561/200000)⟩, ⟨47, true, (20877/100000)⟩, ⟨36, true, (1179/10000)⟩, ⟨79, true, (46359/250000)⟩, ⟨129, true, (2233/20000)⟩, ⟨38, true, (129123/1000000)⟩, ⟨479, true, (12967/100000)⟩, ⟨268, true, (4037/31250)⟩, ⟨149, true, (103137/1000000)⟩, ⟨126, true, (185793/1000000)⟩, ⟨29, true, (4463/40000)⟩, ⟨569, true, (346849/1000000)⟩, ⟨146, true, (51297/125000)⟩, ⟨389, true, (209473/500000)⟩, ⟨245, true, (2619/6250)⟩, ⟨237, true, (43387/125000)⟩, ⟨78, true, (20461/50000)⟩, ⟨124, true, (754957/1000000)⟩, ⟨89, true, (754443/1000000)⟩, ⟨27, true, (137257/1000000)⟩, ⟨17, true, (191543/1000000)⟩, ⟨456, true, (2913/12500)⟩, ⟨67, true, (142319/1000000)⟩, ⟨16, true, (190291/1000000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 48, 49, 50, 52, 53, 57, 59, 60, 65, 66, 69, 70, 72, 73, 76, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 87, 54, 33, 34, 86, 80], ⟨679, true, (4241/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 88, 55, 34, 50, 45, 80], ⟨689, true, (77269/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 24, 53, 97, 102, 47, 50], ⟨247, true, (38671/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 25, 54, 98, 101, 93, 43], ⟨267, true, (4243/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [76, 26, 55, 99, 100, 56, 47], ⟨467, true, (44591/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [18, 5, 98, 58, 106, 51, 97], ⟨236, true, (4141/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [19, 6, 99, 59, 100, 86, 85], ⟨169, true, (68631/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [76, 5, 36, 100, 76], ⟨69, false, (7943/20000)⟩⟩]
def state60 : List Endpoint := [⟨69, false, (7943/20000)⟩, ⟨169, true, (68631/500000)⟩, ⟨236, true, (4141/31250)⟩, ⟨467, true, (44591/250000)⟩, ⟨267, true, (4243/40000)⟩, ⟨247, true, (38671/100000)⟩, ⟨689, true, (77269/200000)⟩, ⟨679, true, (4241/40000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 60, 98, 99, 107, 27, 25], ⟨16, true, (38461/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [74, 92, 29, 6, 74], ⟨127, false, (79357/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [22, 5, 6, 101, 58, 30], ⟨126, true, (37957/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 17, 42, 102, 103, 100, 55], ⟨368, true, (3987/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [76, 18, 43, 103, 77, 51], ⟨146, false, (297373/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [77, 50, 40, 10, 105, 102, 57], ⟨378, true, (236807/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [76, 35, 52, 104, 64, 109, 61], ⟨67, true, (36131/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [74, 13, 46, 53, 60, 100, 99], ⟨456, true, (236713/1000000)⟩⟩]
def state61 : List Endpoint := [⟨456, true, (236713/1000000)⟩, ⟨67, true, (36131/250000)⟩, ⟨378, true, (236807/1000000)⟩, ⟨146, false, (297373/500000)⟩, ⟨368, true, (3987/31250)⟩, ⟨126, true, (37957/200000)⟩, ⟨127, false, (79357/200000)⟩, ⟨16, true, (38461/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [75, 94, 43, 26, 61, 101, 100], ⟨457, true, (63797/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 54, 103, 43, 104, 60, 10], ⟨167, true, (144777/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [75, 96, 104, 4, 21, 33, 112], ⟨17, true, (96787/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 1, 14, 102, 119, 118, 117], ⟨27, true, (138277/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 2, 15, 103, 104, 102, 62], ⟨579, true, (66347/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [77, 102, 45, 43, 51, 108, 9], ⟨367, true, (11063/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [36, 100, 21, 22, 51, 71], ⟨79, true, (94931/500000)⟩⟩, ⟨.polynomial 63, [8, 22], ⟨89, true, (757399/1000000)⟩⟩]
def state62 : List Endpoint := [⟨89, true, (757399/1000000)⟩, ⟨79, true, (94931/500000)⟩, ⟨367, true, (11063/100000)⟩, ⟨579, true, (66347/500000)⟩, ⟨27, true, (138277/1000000)⟩, ⟨17, true, (96787/500000)⟩, ⟨167, true, (144777/1000000)⟩, ⟨457, true, (63797/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 64, [20, 6], ⟨124, true, (378851/500000)⟩⟩, ⟨.polynomial 65, [21, 24], ⟨249, true, (14379/20000)⟩⟩, ⟨.polynomial 66, [22, 25], ⟨289, true, (14379/20000)⟩⟩, ⟨.polynomial 67, [60, 12, 5], ⟨37, true, (186527/500000)⟩⟩, ⟨.polynomial 70, [60, 5, 65], ⟨49, true, (264151/500000)⟩⟩, ⟨.polynomial 71, [14, 122, 29], ⟨78, true, (51929/125000)⟩⟩, ⟨.polynomial 115, [99, 7, 108], ⟨78, false, (593633/1000000)⟩⟩, ⟨.polynomial 74, [25, 27, 9], ⟨237, true, (349217/1000000)⟩⟩]
def state63 : List Endpoint := [⟨237, true, (349217/1000000)⟩, ⟨78, false, (593633/1000000)⟩, ⟨78, true, (51929/125000)⟩, ⟨49, true, (264151/500000)⟩, ⟨37, true, (186527/500000)⟩, ⟨289, true, (14379/20000)⟩, ⟨249, true, (14379/20000)⟩, ⟨124, true, (378851/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 75, [26, 63, 60], ⟨239, true, (57857/125000)⟩⟩, ⟨.polynomial 0, [124, 123, 17], ⟨245, true, (422713/1000000)⟩⟩, ⟨.polynomial 116, [99, 125, 23], ⟨146, false, (59371/100000)⟩⟩, ⟨.polynomial 77, [60, 62, 14], ⟨259, true, (46287/100000)⟩⟩, ⟨.polynomial 78, [25, 74, 59], ⟨128, true, (263869/500000)⟩⟩, ⟨.polynomial 79, [33, 75, 37], ⟨278, true, (413167/1000000)⟩⟩, ⟨.polynomial 80, [24, 124, 116], ⟨389, true, (422807/1000000)⟩⟩, ⟨.polynomial 103, [122, 34, 21], ⟨146, true, (416141/1000000)⟩⟩]
def state64 : List Endpoint := [⟨146, true, (416141/1000000)⟩, ⟨389, true, (422807/1000000)⟩, ⟨278, true, (413167/1000000)⟩, ⟨128, true, (263869/500000)⟩, ⟨259, true, (46287/100000)⟩, ⟨146, false, (59371/100000)⟩, ⟨245, true, (422713/1000000)⟩, ⟨239, true, (57857/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨146, true, (416141/1000000)⟩, ⟨389, true, (422807/1000000)⟩, ⟨278, true, (413167/1000000)⟩, ⟨128, true, (263869/500000)⟩, ⟨259, true, (46287/100000)⟩, ⟨146, false, (59371/100000)⟩, ⟨245, true, (422713/1000000)⟩, ⟨239, true, (57857/125000)⟩, ⟨237, true, (349217/1000000)⟩, ⟨78, false, (593633/1000000)⟩, ⟨78, true, (51929/125000)⟩, ⟨49, true, (264151/500000)⟩, ⟨37, true, (186527/500000)⟩, ⟨289, true, (14379/20000)⟩, ⟨249, true, (14379/20000)⟩, ⟨124, true, (378851/500000)⟩, ⟨89, true, (757399/1000000)⟩, ⟨579, true, (66347/500000)⟩, ⟨27, true, (138277/1000000)⟩, ⟨17, true, (96787/500000)⟩, ⟨167, true, (144777/1000000)⟩, ⟨457, true, (63797/500000)⟩, ⟨456, true, (236713/1000000)⟩, ⟨67, true, (36131/250000)⟩, ⟨378, true, (236807/1000000)⟩, ⟨368, true, (3987/31250)⟩, ⟨127, false, (79357/200000)⟩, ⟨16, true, (38461/200000)⟩, ⟨69, false, (7943/20000)⟩, ⟨169, true, (68631/500000)⟩, ⟨236, true, (4141/31250)⟩, ⟨467, true, (44591/250000)⟩, ⟨267, true, (4243/40000)⟩, ⟨247, true, (38671/100000)⟩, ⟨689, true, (77269/200000)⟩, ⟨679, true, (4241/40000)⟩, ⟨678, true, (44477/250000)⟩, ⟨567, true, (110481/1000000)⟩, ⟨134, false, (87093/100000)⟩, ⟨489, true, (7957/50000)⟩, ⟨234, true, (81793/500000)⟩, ⟨148, true, (14773/40000)⟩, ⟨134, true, (290063/500000)⟩, ⟨278, false, (75637/125000)⟩, ⟨469, false, (60569/100000)⟩, ⟨247, false, (27043/50000)⟩, ⟨689, false, (108077/200000)⟩, ⟨58, true, (23189/40000)⟩, ⟨48, true, (369217/1000000)⟩, ⟨127, true, (48527/200000)⟩, ⟨157, true, (58949/500000)⟩, ⟨279, true, (178399/1000000)⟩, ⟨69, true, (24311/100000)⟩, ⟨269, true, (35561/200000)⟩, ⟨129, true, (2233/20000)⟩, ⟨38, true, (129123/1000000)⟩, ⟨479, true, (12967/100000)⟩, ⟨149, true, (103137/1000000)⟩, ⟨29, true, (4463/40000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 47, 48, 49, 51, 52, 54, 56, 58, 60, 62, 67, 69, 71, 75, 76, 77, 79, 81, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 82, [31, 56, 35], ⟨469, true, (414059/1000000)⟩⟩, ⟨.polynomial 83, [51, 38, 21], ⟨156, true, (93289/250000)⟩⟩, ⟨.polynomial 84, [39, 19, 37], ⟨569, true, (873/2500)⟩⟩, ⟨.polynomial 117, [108, 19, 61, 58, 82], ⟨28, true, (103261/1000000)⟩⟩, ⟨.polynomial 2, [108, 58, 107, 18, 73], ⟨29, true, (111823/1000000)⟩⟩, ⟨.polynomial 85, [20, 37, 100, 54, 50], ⟨126, true, (190323/1000000)⟩⟩, ⟨.polynomial 7, [46, 47, 21, 99, 44], ⟨248, true, (150279/1000000)⟩⟩, ⟨.polynomial 104, [13, 64, 22, 95, 75], ⟨145, true, (16267/125000)⟩⟩]
def state65 : List Endpoint := [⟨145, true, (16267/125000)⟩, ⟨248, true, (150279/1000000)⟩, ⟨126, true, (190323/1000000)⟩, ⟨29, true, (111823/1000000)⟩, ⟨28, true, (103261/1000000)⟩, ⟨569, true, (873/2500)⟩, ⟨156, true, (93289/250000)⟩, ⟨469, true, (414059/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 112, [23, 94, 62, 0, 75], ⟨149, true, (51821/500000)⟩⟩, ⟨.polynomial 113, [111, 43, 106, 62, 37], ⟨268, true, (66053/500000)⟩⟩, ⟨.polynomial 86, [110, 44, 107, 9, 38], ⟨468, true, (187429/1000000)⟩⟩, ⟨.polynomial 11, [44, 96, 13, 98, 37], ⟨478, true, (93739/500000)⟩⟩, ⟨.polynomial 105, [45, 96, 63, 99, 38], ⟨479, true, (33113/250000)⟩⟩, ⟨.polynomial 12, [9, 14, 29, 109, 76], ⟨38, true, (65087/500000)⟩⟩, ⟨.polynomial 15, [9, 97, 112, 27, 87], ⟨129, true, (55939/500000)⟩⟩, ⟨.polynomial 106, [67, 97, 31, 50, 61], ⟨79, true, (95221/500000)⟩⟩]
def state66 : List Endpoint := [⟨79, true, (95221/500000)⟩, ⟨129, true, (55939/500000)⟩, ⟨38, true, (65087/500000)⟩, ⟨479, true, (33113/250000)⟩, ⟨478, true, (93739/500000)⟩, ⟨468, true, (187429/1000000)⟩, ⟨268, true, (66053/500000)⟩, ⟨149, true, (51821/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 88, [112, 68, 17, 118, 23, 113, 79], ⟨36, true, (119767/1000000)⟩⟩, ⟨.polynomial 25, [23, 1, 105, 35, 31, 116, 82], ⟨47, true, (13299/62500)⟩⟩, ⟨.polynomial 90, [50, 34, 53, 14, 69, 115, 27], ⟨269, true, (181729/1000000)⟩⟩, ⟨.polynomial 91, [111, 116, 17, 5, 110, 66, 93], ⟨356, true, (206401/1000000)⟩⟩, ⟨.polynomial 93, [117, 71, 54, 38, 36, 52, 63], ⟨69, true, (1553/6250)⟩⟩, ⟨.polynomial 32, [104, 4, 37, 112, 119, 46, 95], ⟨369, true, (76839/500000)⟩⟩, ⟨.polynomial 94, [37, 47, 63, 52, 15, 113, 86], ⟨346, true, (47959/250000)⟩⟩, ⟨.polynomial 33, [26, 113, 106, 31, 8, 47, 86], ⟨137, true, (98691/500000)⟩⟩]
def state67 : List Endpoint := [⟨137, true, (98691/500000)⟩, ⟨346, true, (47959/250000)⟩, ⟨369, true, (76839/500000)⟩, ⟨69, true, (1553/6250)⟩, ⟨356, true, (206401/1000000)⟩, ⟨269, true, (181729/1000000)⟩, ⟨47, true, (13299/62500)⟩, ⟨36, true, (119767/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 34, [125, 111, 123, 66, 36, 16, 102], ⟨357, true, (207137/1000000)⟩⟩, ⟨.polynomial 95, [57, 16, 60, 40, 6, 112, 30], ⟨279, true, (91147/500000)⟩⟩, ⟨.polynomial 96, [122, 13, 27, 59, 33, 14, 89], ⟨347, true, (299599/1000000)⟩⟩, ⟨.polynomial 97, [131, 24, 38, 121, 22, 49, 95], ⟨56, true, (19741/100000)⟩⟩, ⟨.polynomial 35, [132, 78, 43, 127, 131, 49, 106], ⟨257, true, (6121/40000)⟩⟩, ⟨.polynomial 36, [77, 46, 68, 128, 45, 50, 106], ⟨578, true, (192633/1000000)⟩⟩, ⟨.polynomial 37, [126, 59, 31, 24, 43, 121, 101], ⟨168, true, (26577/125000)⟩⟩, ⟨.polynomial 98, [37, 115, 119, 80, 35, 118, 99], ⟨157, true, (119709/1000000)⟩⟩]
def state68 : List Endpoint := [⟨157, true, (119709/1000000)⟩, ⟨168, true, (26577/125000)⟩, ⟨578, true, (192633/1000000)⟩, ⟨257, true, (6121/40000)⟩, ⟨56, true, (19741/100000)⟩, ⟨347, true, (299599/1000000)⟩, ⟨279, true, (91147/500000)⟩, ⟨357, true, (207137/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨157, true, (119709/1000000)⟩, ⟨168, true, (26577/125000)⟩, ⟨578, true, (192633/1000000)⟩, ⟨257, true, (6121/40000)⟩, ⟨56, true, (19741/100000)⟩, ⟨347, true, (299599/1000000)⟩, ⟨279, true, (91147/500000)⟩, ⟨357, true, (207137/1000000)⟩, ⟨137, true, (98691/500000)⟩, ⟨346, true, (47959/250000)⟩, ⟨369, true, (76839/500000)⟩, ⟨69, true, (1553/6250)⟩, ⟨356, true, (206401/1000000)⟩, ⟨269, true, (181729/1000000)⟩, ⟨47, true, (13299/62500)⟩, ⟨36, true, (119767/1000000)⟩, ⟨79, true, (95221/500000)⟩, ⟨129, true, (55939/500000)⟩, ⟨38, true, (65087/500000)⟩, ⟨479, true, (33113/250000)⟩, ⟨478, true, (93739/500000)⟩, ⟨468, true, (187429/1000000)⟩, ⟨268, true, (66053/500000)⟩, ⟨149, true, (51821/500000)⟩, ⟨145, true, (16267/125000)⟩, ⟨126, true, (190323/1000000)⟩, ⟨29, true, (111823/1000000)⟩, ⟨569, true, (873/2500)⟩, ⟨146, true, (416141/1000000)⟩, ⟨389, true, (422807/1000000)⟩, ⟨259, true, (46287/100000)⟩, ⟨245, true, (422713/1000000)⟩, ⟨237, true, (349217/1000000)⟩, ⟨78, true, (51929/125000)⟩, ⟨124, true, (378851/500000)⟩, ⟨89, true, (757399/1000000)⟩, ⟨27, true, (138277/1000000)⟩, ⟨17, true, (96787/500000)⟩, ⟨457, true, (63797/500000)⟩, ⟨456, true, (236713/1000000)⟩, ⟨67, true, (36131/250000)⟩, ⟨378, true, (236807/1000000)⟩, ⟨16, true, (38461/200000)⟩, ⟨169, true, (68631/500000)⟩, ⟨467, true, (44591/250000)⟩, ⟨267, true, (4243/40000)⟩, ⟨247, true, (38671/100000)⟩, ⟨689, true, (77269/200000)⟩, ⟨679, true, (4241/40000)⟩, ⟨678, true, (44477/250000)⟩, ⟨469, false, (60569/100000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 32, 33, 36, 38, 40, 42, 47, 48, 50, 51, 53, 54, 55, 56, 59, 61, 63, 64, 65, 66, 67, 68, 76, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 99, [31, 47, 80, 22, 30, 21, 60], ⟨568, true, (149661/500000)⟩⟩, ⟨.polynomial 40, [35, 49, 80, 14, 47, 44, 51], ⟨127, true, (124087/500000)⟩⟩, ⟨.polynomial 44, [16, 39, 81], ⟨14, true, (249679/500000)⟩⟩, ⟨.polynomial 45, [95, 92, 24], ⟨48, true, (373429/1000000)⟩⟩, ⟨.polynomial 46, [95, 41, 4], ⟨15, true, (406283/1000000)⟩⟩, ⟨.polynomial 114, [9, 94, 4], ⟨58, true, (147433/250000)⟩⟩, ⟨.polynomial 48, [48, 95, 7], ⟨18, true, (497921/1000000)⟩⟩, ⟨.polynomial 107, [96, 18, 72], ⟨689, false, (107003/200000)⟩⟩]
def state69 : List Endpoint := [⟨689, false, (107003/200000)⟩, ⟨18, true, (497921/1000000)⟩, ⟨58, true, (147433/250000)⟩, ⟨15, true, (406283/1000000)⟩, ⟨48, true, (373429/1000000)⟩, ⟨14, true, (249679/500000)⟩, ⟨127, true, (124087/500000)⟩, ⟨568, true, (149661/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 108, [24, 73, 82], ⟨78, false, (593053/1000000)⟩⟩, ⟨.polynomial 100, [70, 7, 88], ⟨247, false, (535321/1000000)⟩⟩, ⟨.polynomial 109, [97, 70, 23], ⟨469, false, (300883/500000)⟩⟩, ⟨.polynomial 53, [56, 33, 60], ⟨278, true, (416089/1000000)⟩⟩, ⟨.polynomial 54, [18, 67, 86], ⟨278, false, (601201/1000000)⟩⟩, ⟨.polynomial 101, [18, 21, 92], ⟨134, true, (589981/1000000)⟩⟩, ⟨.polynomial 58, [93, 34, 91], ⟨148, true, (186739/500000)⟩⟩, ⟨.polynomial 59, [59, 34, 63], ⟨469, true, (416841/1000000)⟩⟩]
def state70 : List Endpoint := [⟨469, true, (416841/1000000)⟩, ⟨148, true, (186739/500000)⟩, ⟨134, true, (589981/1000000)⟩, ⟨278, false, (601201/1000000)⟩, ⟨278, true, (416089/1000000)⟩, ⟨469, false, (300883/500000)⟩, ⟨247, false, (535321/1000000)⟩, ⟨78, false, (593053/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 110, [48, 6], ⟨234, true, (41619/250000)⟩⟩, ⟨.polynomial 62, [2, 68], ⟨489, true, (160929/1000000)⟩⟩, ⟨.polynomial 102, [13], ⟨13, true, (406283/1000000)⟩⟩, ⟨.polynomial 111, [43], ⟨134, false, (108733/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [93, 29, 112, 35, 111, 27, 58], ⟨567, true, (11101/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [93, 104, 63, 36, 54, 62, 98], ⟨678, true, (11271/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [94, 105, 64, 37, 38, 104, 98], ⟨679, true, (10673/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [95, 106, 65, 38, 58, 52, 98], ⟨689, true, (388313/1000000)⟩⟩]
def state71 : List Endpoint := [⟨689, true, (388313/1000000)⟩, ⟨679, true, (10673/100000)⟩, ⟨678, true, (11271/62500)⟩, ⟨567, true, (11101/100000)⟩, ⟨134, false, (108733/125000)⟩, ⟨13, true, (406283/1000000)⟩, ⟨489, true, (160929/1000000)⟩, ⟨234, true, (41619/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [92, 24, 61, 115, 120, 55, 58], ⟨247, true, (77721/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [93, 25, 62, 116, 119, 111, 50], ⟨267, true, (106713/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [94, 26, 63, 117, 118, 65, 54], ⟨467, true, (36137/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [18, 5, 116, 67, 124, 59, 115], ⟨236, true, (66589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [19, 6, 117, 68, 118, 104, 103], ⟨169, true, (138327/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [94, 5, 40, 118, 94], ⟨69, false, (197591/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [92, 69, 116, 117, 125, 27, 25], ⟨16, true, (24211/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [92, 110, 29, 6, 92], ⟨127, false, (39489/100000)⟩⟩]
def state72 : List Endpoint := [⟨127, false, (39489/100000)⟩, ⟨16, true, (24211/125000)⟩, ⟨69, false, (197591/500000)⟩, ⟨169, true, (138327/1000000)⟩, ⟨236, true, (66589/500000)⟩, ⟨467, true, (36137/200000)⟩, ⟨267, true, (106713/1000000)⟩, ⟨247, true, (77721/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [22, 5, 6, 119, 66, 30], ⟨126, true, (194157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [93, 17, 46, 120, 121, 118, 62], ⟨368, true, (63997/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [94, 18, 47, 121, 95, 57], ⟨146, false, (590769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [95, 54, 41, 10, 123, 120, 64], ⟨378, true, (29903/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [94, 35, 58, 122, 72, 127, 69], ⟨67, true, (145989/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [92, 13, 50, 59, 68, 118, 117], ⟨456, true, (7471/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [93, 112, 44, 26, 69, 119, 118], ⟨457, true, (7999/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [93, 58, 121, 44, 122, 67, 10], ⟨167, true, (36551/250000)⟩⟩]
def state73 : List Endpoint := [⟨167, true, (36551/250000)⟩, ⟨457, true, (7999/62500)⟩, ⟨456, true, (7471/31250)⟩, ⟨67, true, (145989/1000000)⟩, ⟨378, true, (29903/125000)⟩, ⟨146, false, (590769/1000000)⟩, ⟨368, true, (63997/500000)⟩, ⟨126, true, (194157/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨167, true, (36551/250000)⟩, ⟨457, true, (7999/62500)⟩, ⟨456, true, (7471/31250)⟩, ⟨67, true, (145989/1000000)⟩, ⟨378, true, (29903/125000)⟩, ⟨146, false, (590769/1000000)⟩, ⟨368, true, (63997/500000)⟩, ⟨126, true, (194157/1000000)⟩, ⟨127, false, (39489/100000)⟩, ⟨16, true, (24211/125000)⟩, ⟨69, false, (197591/500000)⟩, ⟨169, true, (138327/1000000)⟩, ⟨236, true, (66589/500000)⟩, ⟨467, true, (36137/200000)⟩, ⟨267, true, (106713/1000000)⟩, ⟨247, true, (77721/200000)⟩, ⟨689, true, (388313/1000000)⟩, ⟨679, true, (10673/100000)⟩, ⟨678, true, (11271/62500)⟩, ⟨567, true, (11101/100000)⟩, ⟨134, false, (108733/125000)⟩, ⟨13, true, (406283/1000000)⟩, ⟨489, true, (160929/1000000)⟩, ⟨234, true, (41619/250000)⟩, ⟨148, true, (186739/500000)⟩, ⟨134, true, (589981/1000000)⟩, ⟨278, false, (601201/1000000)⟩, ⟨469, false, (300883/500000)⟩, ⟨247, false, (535321/1000000)⟩, ⟨689, false, (107003/200000)⟩, ⟨18, true, (497921/1000000)⟩, ⟨58, true, (147433/250000)⟩, ⟨48, true, (373429/1000000)⟩, ⟨127, true, (124087/500000)⟩, ⟨157, true, (119709/1000000)⟩, ⟨168, true, (26577/125000)⟩, ⟨578, true, (192633/1000000)⟩, ⟨257, true, (6121/40000)⟩, ⟨279, true, (91147/500000)⟩, ⟨369, true, (76839/500000)⟩, ⟨69, true, (1553/6250)⟩, ⟨356, true, (206401/1000000)⟩, ⟨269, true, (181729/1000000)⟩, ⟨47, true, (13299/62500)⟩, ⟨36, true, (119767/1000000)⟩, ⟨129, true, (55939/500000)⟩, ⟨38, true, (65087/500000)⟩, ⟨479, true, (33113/250000)⟩, ⟨268, true, (66053/500000)⟩, ⟨149, true, (51821/500000)⟩, ⟨29, true, (111823/1000000)⟩, ⟨569, true, (873/2500)⟩, ⟨89, true, (757399/1000000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 32, 33, 34, 36, 38, 40, 41, 42, 43, 46, 50, 51, 52, 53, 54, 55, 57, 58, 59, 62, 63, 66, 67, 75, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [55, 76, 84, 4, 21, 30, 92], ⟨17, true, (24369/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 1, 14, 82, 99, 98, 97], ⟨27, true, (139031/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 2, 15, 83, 84, 82, 53], ⟨579, true, (133331/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 82, 39, 37, 44, 88, 9], ⟨367, true, (3473/31250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [33, 80, 21, 22, 44, 56], ⟨79, true, (38857/200000)⟩⟩, ⟨.polynomial 63, [8, 22], ⟨89, true, (759569/1000000)⟩⟩, ⟨.polynomial 64, [20, 6], ⟨124, true, (759767/1000000)⟩⟩, ⟨.polynomial 65, [21, 24], ⟨249, true, (720293/1000000)⟩⟩]
def state74 : List Endpoint := [⟨249, true, (720293/1000000)⟩, ⟨124, true, (759767/1000000)⟩, ⟨89, true, (759569/1000000)⟩, ⟨79, true, (38857/200000)⟩, ⟨367, true, (3473/31250)⟩, ⟨579, true, (133331/1000000)⟩, ⟨27, true, (139031/1000000)⟩, ⟨17, true, (24369/125000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 66, [22, 25], ⟨289, true, (720293/1000000)⟩⟩, ⟨.polynomial 67, [53, 12, 5], ⟨37, true, (94223/250000)⟩⟩, ⟨.polynomial 70, [53, 5, 57], ⟨49, true, (539521/1000000)⟩⟩, ⟨.polynomial 71, [14, 102, 29], ⟨78, true, (16773/40000)⟩⟩, ⟨.polynomial 115, [79, 7, 88], ⟨78, false, (58921/100000)⟩⟩, ⟨.polynomial 74, [25, 27, 9], ⟨237, true, (351027/1000000)⟩⟩, ⟨.polynomial 75, [26, 56, 53], ⟨239, true, (93717/200000)⟩⟩, ⟨.polynomial 0, [104, 103, 17], ⟨245, true, (26567/62500)⟩⟩]
def state75 : List Endpoint := [⟨245, true, (26567/62500)⟩, ⟨239, true, (93717/200000)⟩, ⟨237, true, (351027/1000000)⟩, ⟨78, false, (58921/100000)⟩, ⟨78, true, (16773/40000)⟩, ⟨49, true, (539521/1000000)⟩, ⟨37, true, (94223/250000)⟩, ⟨289, true, (720293/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 116, [79, 105, 23], ⟨146, false, (294669/500000)⟩⟩, ⟨.polynomial 77, [54, 55, 14], ⟨259, true, (9373/20000)⟩⟩, ⟨.polynomial 78, [25, 66, 53], ⟨128, true, (538879/1000000)⟩⟩, ⟨.polynomial 79, [33, 67, 37], ⟨278, true, (83831/200000)⟩⟩, ⟨.polynomial 80, [24, 104, 96], ⟨389, true, (53153/125000)⟩⟩, ⟨.polynomial 103, [102, 34, 21], ⟨146, true, (419889/1000000)⟩⟩, ⟨.polynomial 82, [35, 69, 39], ⟨469, true, (419867/1000000)⟩⟩, ⟨.polynomial 83, [57, 42, 23], ⟨156, true, (376923/1000000)⟩⟩]
def state76 : List Endpoint := [⟨156, true, (376923/1000000)⟩, ⟨469, true, (419867/1000000)⟩, ⟨146, true, (419889/1000000)⟩, ⟨389, true, (53153/125000)⟩, ⟨278, true, (83831/200000)⟩, ⟨128, true, (538879/1000000)⟩, ⟨259, true, (9373/20000)⟩, ⟨146, false, (294669/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 84, [43, 21, 41], ⟨569, true, (351071/1000000)⟩⟩, ⟨.polynomial 117, [124, 19, 75, 71, 98], ⟨28, true, (103689/1000000)⟩⟩, ⟨.polynomial 2, [124, 71, 123, 18, 89], ⟨29, true, (56019/500000)⟩⟩, ⟨.polynomial 85, [20, 41, 116, 60, 55], ⟨126, true, (194569/1000000)⟩⟩, ⟨.polynomial 7, [51, 52, 21, 115, 48], ⟨248, true, (76353/500000)⟩⟩, ⟨.polynomial 104, [13, 78, 22, 111, 91], ⟨145, true, (130877/1000000)⟩⟩, ⟨.polynomial 112, [23, 110, 75, 0, 91], ⟨149, true, (104013/1000000)⟩⟩, ⟨.polynomial 113, [127, 47, 122, 73, 41], ⟨268, true, (2683/20000)⟩⟩]
def state77 : List Endpoint := [⟨268, true, (2683/20000)⟩, ⟨149, true, (104013/1000000)⟩, ⟨145, true, (130877/1000000)⟩, ⟨248, true, (76353/500000)⟩, ⟨126, true, (194569/1000000)⟩, ⟨29, true, (56019/500000)⟩, ⟨28, true, (103689/1000000)⟩, ⟨569, true, (351071/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 86, [126, 48, 123, 9, 42], ⟨468, true, (11887/62500)⟩⟩, ⟨.polynomial 11, [48, 112, 13, 114, 41], ⟨478, true, (95117/500000)⟩⟩, ⟨.polynomial 105, [49, 112, 72, 115, 42], ⟨479, true, (134451/1000000)⟩⟩, ⟨.polynomial 12, [9, 14, 29, 125, 92], ⟨38, true, (130897/1000000)⟩⟩, ⟨.polynomial 15, [9, 113, 128, 27, 103], ⟨129, true, (112089/1000000)⟩⟩, ⟨.polynomial 106, [77, 113, 31, 54, 66], ⟨79, true, (97359/500000)⟩⟩, ⟨.polynomial 88, [128, 78, 17, 134, 23, 129, 95], ⟨36, true, (60601/500000)⟩⟩, ⟨.polynomial 25, [23, 1, 121, 37, 31, 132, 98], ⟨47, true, (108027/500000)⟩⟩]
def state78 : List Endpoint := [⟨47, true, (108027/500000)⟩, ⟨36, true, (60601/500000)⟩, ⟨79, true, (97359/500000)⟩, ⟨129, true, (112089/1000000)⟩, ⟨38, true, (130897/1000000)⟩, ⟨479, true, (134451/1000000)⟩, ⟨478, true, (95117/500000)⟩, ⟨468, true, (11887/62500)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨47, true, (108027/500000)⟩, ⟨36, true, (60601/500000)⟩, ⟨79, true, (97359/500000)⟩, ⟨129, true, (112089/1000000)⟩, ⟨38, true, (130897/1000000)⟩, ⟨479, true, (134451/1000000)⟩, ⟨478, true, (95117/500000)⟩, ⟨468, true, (11887/62500)⟩, ⟨268, true, (2683/20000)⟩, ⟨149, true, (104013/1000000)⟩, ⟨145, true, (130877/1000000)⟩, ⟨248, true, (76353/500000)⟩, ⟨126, true, (194569/1000000)⟩, ⟨29, true, (56019/500000)⟩, ⟨28, true, (103689/1000000)⟩, ⟨569, true, (351071/1000000)⟩, ⟨156, true, (376923/1000000)⟩, ⟨146, true, (419889/1000000)⟩, ⟨389, true, (53153/125000)⟩, ⟨128, true, (538879/1000000)⟩, ⟨259, true, (9373/20000)⟩, ⟨146, false, (294669/500000)⟩, ⟨245, true, (26567/62500)⟩, ⟨239, true, (93717/200000)⟩, ⟨237, true, (351027/1000000)⟩, ⟨78, false, (58921/100000)⟩, ⟨78, true, (16773/40000)⟩, ⟨49, true, (539521/1000000)⟩, ⟨37, true, (94223/250000)⟩, ⟨289, true, (720293/1000000)⟩, ⟨124, true, (759767/1000000)⟩, ⟨89, true, (759569/1000000)⟩, ⟨579, true, (133331/1000000)⟩, ⟨27, true, (139031/1000000)⟩, ⟨17, true, (24369/125000)⟩, ⟨457, true, (7999/62500)⟩, ⟨456, true, (7471/31250)⟩, ⟨67, true, (145989/1000000)⟩, ⟨378, true, (29903/125000)⟩, ⟨368, true, (63997/500000)⟩, ⟨16, true, (24211/125000)⟩, ⟨169, true, (138327/1000000)⟩, ⟨236, true, (66589/500000)⟩, ⟨467, true, (36137/200000)⟩, ⟨267, true, (106713/1000000)⟩, ⟨247, true, (77721/200000)⟩, ⟨689, true, (388313/1000000)⟩, ⟨679, true, (10673/100000)⟩, ⟨678, true, (11271/62500)⟩, ⟨489, true, (160929/1000000)⟩, ⟨148, true, (186739/500000)⟩, ⟨134, true, (589981/1000000)⟩, ⟨278, false, (601201/1000000)⟩, ⟨469, false, (300883/500000)⟩, ⟨58, true, (147433/250000)⟩, ⟨48, true, (373429/1000000)⟩, ⟨127, true, (124087/500000)⟩, ⟨157, true, (119709/1000000)⟩, ⟨279, true, (91147/500000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 37, 38, 39, 41, 42, 43, 44, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 62, 64, 65, 66, 67, 71, 72, 73, 74, 78, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 90, [44, 31, 47, 14, 58, 97, 25], ⟨269, true, (92561/500000)⟩⟩, ⟨.polynomial 91, [93, 98, 17, 5, 92, 55, 75], ⟨356, true, (4173/20000)⟩⟩, ⟨.polynomial 93, [99, 60, 48, 35, 33, 46, 54], ⟨69, true, (252821/1000000)⟩⟩, ⟨.polynomial 32, [86, 4, 34, 94, 101, 42, 77], ⟨369, true, (154529/1000000)⟩⟩, ⟨.polynomial 94, [34, 43, 54, 46, 15, 95, 68], ⟨346, true, (193759/1000000)⟩⟩, ⟨.polynomial 33, [24, 95, 88, 29, 8, 43, 68], ⟨137, true, (99753/500000)⟩⟩, ⟨.polynomial 34, [107, 93, 105, 57, 34, 16, 84], ⟨357, true, (52347/250000)⟩⟩, ⟨.polynomial 95, [51, 16, 54, 37, 6, 94, 28], ⟨279, true, (185641/1000000)⟩⟩]
def state79 : List Endpoint := [⟨279, true, (185641/1000000)⟩, ⟨357, true, (52347/250000)⟩, ⟨137, true, (99753/500000)⟩, ⟨346, true, (193759/1000000)⟩, ⟨369, true, (154529/1000000)⟩, ⟨69, true, (252821/1000000)⟩, ⟨356, true, (4173/20000)⟩, ⟨269, true, (92561/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 96, [104, 13, 26, 53, 31, 14, 71], ⟨347, true, (60899/200000)⟩⟩, ⟨.polynomial 97, [113, 24, 36, 103, 22, 45, 77], ⟨56, true, (39911/200000)⟩⟩, ⟨.polynomial 35, [114, 67, 40, 109, 113, 45, 88], ⟨257, true, (153999/1000000)⟩⟩, ⟨.polynomial 36, [66, 43, 60, 110, 42, 46, 88], ⟨578, true, (97239/500000)⟩⟩, ⟨.polynomial 37, [108, 53, 30, 24, 41, 103, 83], ⟨168, true, (107961/500000)⟩⟩, ⟨.polynomial 98, [35, 97, 101, 69, 33, 100, 81], ⟨157, true, (3029/25000)⟩⟩, ⟨.polynomial 99, [36, 60, 102, 22, 34, 21, 82], ⟨568, true, (152123/500000)⟩⟩, ⟨.polynomial 40, [45, 62, 102, 14, 60, 56, 68], ⟨127, true, (25269/100000)⟩⟩]
def state80 : List Endpoint := [⟨127, true, (25269/100000)⟩, ⟨568, true, (152123/500000)⟩, ⟨157, true, (3029/25000)⟩, ⟨168, true, (107961/500000)⟩, ⟨578, true, (97239/500000)⟩, ⟨257, true, (153999/1000000)⟩, ⟨56, true, (39911/200000)⟩, ⟨347, true, (60899/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 44, [16, 50, 103], ⟨14, true, (252003/500000)⟩⟩, ⟨.polynomial 45, [117, 114, 24], ⟨48, true, (5878/15625)⟩⟩, ⟨.polynomial 46, [117, 52, 4], ⟨15, true, (51139/125000)⟩⟩, ⟨.polynomial 114, [9, 116, 4], ⟨58, true, (596801/1000000)⟩⟩, ⟨.polynomial 47, [119, 22, 52], ⟨59, true, (421049/1000000)⟩⟩, ⟨.polynomial 48, [61, 118, 8], ⟨18, true, (50261/100000)⟩⟩, ⟨.polynomial 107, [119, 19, 95], ⟨689, false, (265337/500000)⟩⟩, ⟨.polynomial 108, [25, 96, 105], ⟨78, false, (588777/1000000)⟩⟩]
def state81 : List Endpoint := [⟨78, false, (588777/1000000)⟩, ⟨689, false, (265337/500000)⟩, ⟨18, true, (50261/100000)⟩, ⟨59, true, (421049/1000000)⟩, ⟨58, true, (596801/1000000)⟩, ⟨15, true, (51139/125000)⟩, ⟨48, true, (5878/15625)⟩, ⟨14, true, (252003/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 100, [93, 8, 111], ⟨247, false, (106161/200000)⟩⟩, ⟨.polynomial 109, [120, 93, 24], ⟨469, false, (598373/1000000)⟩⟩, ⟨.polynomial 53, [70, 34, 74], ⟨278, true, (421199/1000000)⟩⟩, ⟨.polynomial 54, [19, 90, 109], ⟨278, false, (298927/500000)⟩⟩, ⟨.polynomial 101, [19, 22, 115], ⟨134, true, (597001/1000000)⟩⟩, ⟨.polynomial 58, [116, 35, 114], ⟨148, true, (188117/500000)⟩⟩, ⟨.polynomial 59, [73, 35, 77], ⟨469, true, (210933/500000)⟩⟩, ⟨.polynomial 110, [55, 6], ⟨234, true, (168889/1000000)⟩⟩]
def state82 : List Endpoint := [⟨234, true, (168889/1000000)⟩, ⟨469, true, (210933/500000)⟩, ⟨148, true, (188117/500000)⟩, ⟨134, true, (597001/1000000)⟩, ⟨278, false, (298927/500000)⟩, ⟨278, true, (421199/1000000)⟩, ⟨469, false, (598373/1000000)⟩, ⟨247, false, (106161/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨234, true, (168889/1000000)⟩, ⟨469, true, (210933/500000)⟩, ⟨148, true, (188117/500000)⟩, ⟨134, true, (597001/1000000)⟩, ⟨278, false, (298927/500000)⟩, ⟨278, true, (421199/1000000)⟩, ⟨469, false, (598373/1000000)⟩, ⟨247, false, (106161/200000)⟩, ⟨78, false, (588777/1000000)⟩, ⟨689, false, (265337/500000)⟩, ⟨18, true, (50261/100000)⟩, ⟨59, true, (421049/1000000)⟩, ⟨58, true, (596801/1000000)⟩, ⟨15, true, (51139/125000)⟩, ⟨48, true, (5878/15625)⟩, ⟨14, true, (252003/500000)⟩, ⟨127, true, (25269/100000)⟩, ⟨568, true, (152123/500000)⟩, ⟨157, true, (3029/25000)⟩, ⟨578, true, (97239/500000)⟩, ⟨257, true, (153999/1000000)⟩, ⟨347, true, (60899/200000)⟩, ⟨279, true, (185641/1000000)⟩, ⟨357, true, (52347/250000)⟩, ⟨346, true, (193759/1000000)⟩, ⟨369, true, (154529/1000000)⟩, ⟨69, true, (252821/1000000)⟩, ⟨356, true, (4173/20000)⟩, ⟨269, true, (92561/500000)⟩, ⟨47, true, (108027/500000)⟩, ⟨36, true, (60601/500000)⟩, ⟨79, true, (97359/500000)⟩, ⟨129, true, (112089/1000000)⟩, ⟨38, true, (130897/1000000)⟩, ⟨479, true, (134451/1000000)⟩, ⟨268, true, (2683/20000)⟩, ⟨149, true, (104013/1000000)⟩, ⟨145, true, (130877/1000000)⟩, ⟨126, true, (194569/1000000)⟩, ⟨29, true, (56019/500000)⟩, ⟨569, true, (351071/1000000)⟩, ⟨146, true, (419889/1000000)⟩, ⟨389, true, (53153/125000)⟩, ⟨245, true, (26567/62500)⟩, ⟨237, true, (351027/1000000)⟩, ⟨78, true, (16773/40000)⟩, ⟨124, true, (759767/1000000)⟩, ⟨89, true, (759569/1000000)⟩, ⟨27, true, (139031/1000000)⟩, ⟨17, true, (24369/125000)⟩, ⟨457, true, (7999/62500)⟩, ⟨456, true, (7471/31250)⟩, ⟨67, true, (145989/1000000)⟩, ⟨378, true, (29903/125000)⟩, ⟨16, true, (24211/125000)⟩, ⟨189, false, (5845233866251/10040000000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 42, 44, 45, 47, 49, 50, 54, 56, 58, 62, 63, 65, 66, 67, 68, 69, 70, 72, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 62, [2, 55], ⟨489, true, (162117/1000000)⟩⟩, ⟨.polynomial 102, [14], ⟨13, true, (51139/125000)⟩⟩, ⟨.polynomial 111, [39], ⟨134, false, (869123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [80, 27, 99, 33, 98, 26, 53], ⟨567, true, (13923/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 91, 58, 34, 49, 57, 85], ⟨678, true, (36379/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 92, 59, 35, 36, 91, 85], ⟨679, true, (107333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 93, 60, 36, 53, 48, 85], ⟨689, true, (38963/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [81, 90, 56, 36, 18, 91, 89], ⟨579, true, (33379/250000)⟩⟩]
def state83 : List Endpoint := [⟨579, true, (33379/250000)⟩, ⟨689, true, (38963/100000)⟩, ⟨679, true, (107333/1000000)⟩, ⟨678, true, (36379/200000)⟩, ⟨567, true, (13923/125000)⟩, ⟨134, false, (869123/1000000)⟩, ⟨13, true, (51139/125000)⟩, ⟨489, true, (162117/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [80, 26, 57, 103, 108, 51, 54], ⟨247, true, (389893/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [81, 27, 58, 104, 107, 99, 47], ⟨267, true, (6707/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [81, 2, 41, 105, 106, 61, 11], ⟨467, true, (45609/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [19, 6, 104, 63, 112, 55, 103], ⟨236, true, (33439/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [20, 7, 105, 64, 106, 92, 91], ⟨169, true, (139119/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [82, 6, 39, 106, 82], ⟨69, false, (78773/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [82, 101, 52, 2, 19, 67, 95], ⟨678, true, (91177/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [81, 66, 105, 106, 114, 30, 28], ⟨16, true, (97367/500000)⟩⟩]
def state84 : List Endpoint := [⟨16, true, (97367/500000)⟩, ⟨678, true, (91177/500000)⟩, ⟨69, false, (78773/200000)⟩, ⟨169, true, (139119/1000000)⟩, ⟨236, true, (33439/250000)⟩, ⟨467, true, (45609/250000)⟩, ⟨267, true, (6707/62500)⟩, ⟨247, true, (389893/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [81, 99, 32, 7, 81], ⟨127, false, (196801/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [82, 100, 33, 8, 82], ⟨147, false, (29239/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [25, 7, 8, 109, 64, 34], ⟨126, true, (197873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [26, 8, 9, 110, 84, 1], ⟨146, false, (586711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [84, 21, 48, 111, 112, 109, 62], ⟨368, true, (513/4000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [85, 55, 43, 12, 113, 110, 63], ⟨378, true, (15049/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [84, 39, 57, 112, 70, 117, 67], ⟨67, true, (7349/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [82, 16, 51, 58, 66, 108, 107], ⟨456, true, (30077/125000)⟩⟩]
def state85 : List Endpoint := [⟨456, true, (30077/125000)⟩, ⟨67, true, (7349/50000)⟩, ⟨378, true, (15049/62500)⟩, ⟨368, true, (513/4000)⟩, ⟨146, false, (586711/1000000)⟩, ⟨126, true, (197873/1000000)⟩, ⟨147, false, (29239/125000)⟩, ⟨127, false, (196801/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [83, 102, 46, 29, 67, 109, 108], ⟨457, true, (64117/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [83, 59, 111, 46, 112, 66, 12], ⟨167, true, (147193/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [83, 104, 112, 4, 24, 36, 120], ⟨17, true, (196019/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 1, 16, 110, 127, 126, 125], ⟨27, true, (139663/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 2, 17, 111, 112, 110, 68], ⟨579, true, (133907/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [85, 110, 48, 47, 56, 116, 8], ⟨367, true, (22299/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [39, 108, 24, 15, 56, 77], ⟨79, true, (39587/200000)⟩⟩, ⟨.polynomial 63, [8, 25], ⟨89, true, (761163/1000000)⟩⟩]
def state86 : List Endpoint := [⟨89, true, (761163/1000000)⟩, ⟨79, true, (39587/200000)⟩, ⟨367, true, (22299/200000)⟩, ⟨579, true, (133907/1000000)⟩, ⟨27, true, (139663/1000000)⟩, ⟨17, true, (196019/1000000)⟩, ⟨167, true, (147193/1000000)⟩, ⟨457, true, (64117/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨89, true, (761163/1000000)⟩, ⟨79, true, (39587/200000)⟩, ⟨367, true, (22299/200000)⟩, ⟨579, true, (133907/1000000)⟩, ⟨27, true, (139663/1000000)⟩, ⟨17, true, (196019/1000000)⟩, ⟨167, true, (147193/1000000)⟩, ⟨457, true, (64117/500000)⟩, ⟨456, true, (30077/125000)⟩, ⟨67, true, (7349/50000)⟩, ⟨378, true, (15049/62500)⟩, ⟨368, true, (513/4000)⟩, ⟨126, true, (197873/1000000)⟩, ⟨127, false, (196801/500000)⟩, ⟨16, true, (97367/500000)⟩, ⟨678, true, (91177/500000)⟩, ⟨69, false, (78773/200000)⟩, ⟨169, true, (139119/1000000)⟩, ⟨236, true, (33439/250000)⟩, ⟨467, true, (45609/250000)⟩, ⟨267, true, (6707/62500)⟩, ⟨247, true, (389893/1000000)⟩, ⟨689, true, (38963/100000)⟩, ⟨679, true, (107333/1000000)⟩, ⟨567, true, (13923/125000)⟩, ⟨134, false, (869123/1000000)⟩, ⟨489, true, (162117/1000000)⟩, ⟨234, true, (168889/1000000)⟩, ⟨148, true, (188117/500000)⟩, ⟨134, true, (597001/1000000)⟩, ⟨278, false, (298927/500000)⟩, ⟨469, false, (598373/1000000)⟩, ⟨247, false, (106161/200000)⟩, ⟨689, false, (265337/500000)⟩, ⟨58, true, (596801/1000000)⟩, ⟨48, true, (5878/15625)⟩, ⟨127, true, (25269/100000)⟩, ⟨157, true, (3029/25000)⟩, ⟨257, true, (153999/1000000)⟩, ⟨279, true, (185641/1000000)⟩, ⟨369, true, (154529/1000000)⟩, ⟨69, true, (252821/1000000)⟩, ⟨269, true, (92561/500000)⟩, ⟨36, true, (60601/500000)⟩, ⟨129, true, (112089/1000000)⟩, ⟨38, true, (130897/1000000)⟩, ⟨479, true, (134451/1000000)⟩, ⟨268, true, (2683/20000)⟩, ⟨149, true, (104013/1000000)⟩, ⟨29, true, (56019/500000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 36, 38, 39, 41, 44, 46, 48, 50, 52, 54, 57, 58, 60, 62, 64, 65, 66, 67, 68, 71, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 64, [20, 6], ⟨124, true, (152271/200000)⟩⟩, ⟨.polynomial 65, [21, 24], ⟨249, true, (144299/200000)⟩⟩, ⟨.polynomial 66, [22, 25], ⟨289, true, (144299/200000)⟩⟩, ⟨.polynomial 67, [46, 12, 5], ⟨37, true, (379677/1000000)⟩⟩, ⟨.polynomial 71, [13, 90, 19], ⟨78, true, (211167/500000)⟩⟩, ⟨.polynomial 115, [67, 6, 76], ⟨78, false, (14639/25000)⟩⟩, ⟨.polynomial 74, [24, 26, 8], ⟨237, true, (352563/1000000)⟩⟩, ⟨.polynomial 75, [25, 49, 47], ⟨239, true, (473407/1000000)⟩⟩]
def state87 : List Endpoint := [⟨239, true, (473407/1000000)⟩, ⟨237, true, (352563/1000000)⟩, ⟨78, false, (14639/25000)⟩, ⟨78, true, (211167/500000)⟩, ⟨37, true, (379677/1000000)⟩, ⟨289, true, (144299/200000)⟩, ⟨249, true, (144299/200000)⟩, ⟨124, true, (152271/200000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 0, [92, 91, 16], ⟨245, true, (53327/125000)⟩⟩, ⟨.polynomial 116, [68, 93, 21], ⟨146, false, (292811/500000)⟩⟩, ⟨.polynomial 77, [48, 49, 13], ⟨259, true, (473547/1000000)⟩⟩, ⟨.polynomial 79, [31, 58, 26], ⟨278, true, (52977/125000)⟩⟩, ⟨.polynomial 80, [22, 91, 83], ⟨389, true, (13337/31250)⟩⟩, ⟨.polynomial 103, [89, 32, 19], ⟨146, true, (422629/1000000)⟩⟩, ⟨.polynomial 82, [33, 60, 37], ⟨469, true, (21211/50000)⟩⟩, ⟨.polynomial 83, [52, 39, 21], ⟨156, true, (379737/1000000)⟩⟩]
def state88 : List Endpoint := [⟨156, true, (379737/1000000)⟩, ⟨469, true, (21211/50000)⟩, ⟨146, true, (422629/1000000)⟩, ⟨389, true, (13337/31250)⟩, ⟨278, true, (52977/125000)⟩, ⟨259, true, (473547/1000000)⟩, ⟨146, false, (292811/500000)⟩, ⟨245, true, (53327/125000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 84, [40, 19, 39], ⟨569, true, (22039/62500)⟩⟩, ⟨.polynomial 117, [111, 17, 66, 62, 85], ⟨28, true, (52001/500000)⟩⟩, ⟨.polynomial 2, [111, 62, 110, 16, 77], ⟨29, true, (112233/1000000)⟩⟩, ⟨.polynomial 85, [18, 39, 103, 55, 51], ⟨126, true, (99097/500000)⟩⟩, ⟨.polynomial 7, [47, 48, 19, 102, 45], ⟨248, true, (77289/500000)⟩⟩, ⟨.polynomial 104, [12, 69, 20, 98, 79], ⟨145, true, (131409/1000000)⟩⟩, ⟨.polynomial 112, [21, 97, 66, 0, 79], ⟨149, true, (1043/10000)⟩⟩, ⟨.polynomial 113, [114, 45, 109, 65, 39], ⟨268, true, (135711/1000000)⟩⟩]
def state89 : List Endpoint := [⟨268, true, (135711/1000000)⟩, ⟨149, true, (1043/10000)⟩, ⟨145, true, (131409/1000000)⟩, ⟨248, true, (77289/500000)⟩, ⟨126, true, (99097/500000)⟩, ⟨29, true, (112233/1000000)⟩, ⟨28, true, (52001/500000)⟩, ⟨569, true, (22039/62500)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 86, [113, 46, 110, 9, 40], ⟨468, true, (192167/1000000)⟩⟩, ⟨.polynomial 11, [46, 99, 13, 101, 38], ⟨478, true, (96131/500000)⟩⟩, ⟨.polynomial 105, [47, 99, 65, 102, 39], ⟨479, true, (67993/500000)⟩⟩, ⟨.polynomial 12, [9, 14, 27, 112, 80], ⟨38, true, (131403/1000000)⟩⟩, ⟨.polynomial 15, [9, 100, 115, 25, 90], ⟨129, true, (112279/1000000)⟩⟩, ⟨.polynomial 106, [70, 100, 29, 52, 62], ⟨79, true, (198257/1000000)⟩⟩, ⟨.polynomial 88, [115, 71, 17, 121, 22, 116, 83], ⟨36, true, (122339/1000000)⟩⟩, ⟨.polynomial 25, [22, 1, 108, 35, 29, 119, 86], ⟨47, true, (43737/200000)⟩⟩]
def state90 : List Endpoint := [⟨47, true, (43737/200000)⟩, ⟨36, true, (122339/1000000)⟩, ⟨79, true, (198257/1000000)⟩, ⟨129, true, (112279/1000000)⟩, ⟨38, true, (131403/1000000)⟩, ⟨479, true, (67993/500000)⟩, ⟨478, true, (96131/500000)⟩, ⟨468, true, (192167/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 90, [52, 32, 55, 14, 71, 118, 26], ⟨269, true, (188041/1000000)⟩⟩, ⟨.polynomial 91, [114, 119, 17, 5, 113, 67, 96], ⟨356, true, (210267/1000000)⟩⟩, ⟨.polynomial 93, [120, 73, 56, 38, 34, 54, 64], ⟨69, true, (256523/1000000)⟩⟩, ⟨.polynomial 32, [107, 4, 35, 115, 122, 46, 98], ⟨369, true, (155179/1000000)⟩⟩, ⟨.polynomial 94, [35, 47, 64, 54, 15, 116, 90], ⟨346, true, (3903/20000)⟩⟩, ⟨.polynomial 34, [127, 113, 125, 66, 33, 15, 104], ⟨357, true, (211007/1000000)⟩⟩, ⟨.polynomial 95, [58, 15, 61, 37, 5, 114, 28], ⟨279, true, (37703/200000)⟩⟩, ⟨.polynomial 96, [124, 12, 26, 60, 31, 13, 92], ⟨347, true, (308119/1000000)⟩⟩]
def state91 : List Endpoint := [⟨347, true, (308119/1000000)⟩, ⟨279, true, (37703/200000)⟩, ⟨357, true, (211007/1000000)⟩, ⟨346, true, (3903/20000)⟩, ⟨369, true, (155179/1000000)⟩, ⟨69, true, (256523/1000000)⟩, ⟨356, true, (210267/1000000)⟩, ⟨269, true, (188041/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨347, true, (308119/1000000)⟩, ⟨279, true, (37703/200000)⟩, ⟨357, true, (211007/1000000)⟩, ⟨346, true, (3903/20000)⟩, ⟨369, true, (155179/1000000)⟩, ⟨69, true, (256523/1000000)⟩, ⟨356, true, (210267/1000000)⟩, ⟨269, true, (188041/1000000)⟩, ⟨47, true, (43737/200000)⟩, ⟨36, true, (122339/1000000)⟩, ⟨79, true, (198257/1000000)⟩, ⟨129, true, (112279/1000000)⟩, ⟨38, true, (131403/1000000)⟩, ⟨479, true, (67993/500000)⟩, ⟨468, true, (192167/1000000)⟩, ⟨268, true, (135711/1000000)⟩, ⟨149, true, (1043/10000)⟩, ⟨126, true, (99097/500000)⟩, ⟨29, true, (112233/1000000)⟩, ⟨569, true, (22039/62500)⟩, ⟨146, true, (422629/1000000)⟩, ⟨389, true, (13337/31250)⟩, ⟨259, true, (473547/1000000)⟩, ⟨245, true, (53327/125000)⟩, ⟨237, true, (352563/1000000)⟩, ⟨78, true, (211167/500000)⟩, ⟨289, true, (144299/200000)⟩, ⟨124, true, (152271/200000)⟩, ⟨89, true, (761163/1000000)⟩, ⟨579, true, (133907/1000000)⟩, ⟨27, true, (139663/1000000)⟩, ⟨17, true, (196019/1000000)⟩, ⟨457, true, (64117/500000)⟩, ⟨456, true, (30077/125000)⟩, ⟨67, true, (7349/50000)⟩, ⟨378, true, (15049/62500)⟩, ⟨16, true, (97367/500000)⟩, ⟨678, true, (91177/500000)⟩, ⟨169, true, (139119/1000000)⟩, ⟨467, true, (45609/250000)⟩, ⟨267, true, (6707/62500)⟩, ⟨247, true, (389893/1000000)⟩, ⟨689, true, (38963/100000)⟩, ⟨679, true, (107333/1000000)⟩, ⟨489, true, (162117/1000000)⟩, ⟨469, false, (598373/1000000)⟩, ⟨48, true, (5878/15625)⟩, ⟨127, true, (25269/100000)⟩, ⟨157, true, (3029/25000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (13117389093/15750250000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 23, 26, 27, 29, 31, 33, 35, 37, 39, 40, 43, 44, 45, 47, 48, 49, 50, 54, 55, 57, 59, 60, 61, 62, 63, 66, 71, 75, 76, 77, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 35, [89, 48, 27, 85, 88, 32, 65], ⟨257, true, (154763/1000000)⟩⟩, ⟨.polynomial 36, [47, 30, 45, 86, 29, 33, 65], ⟨578, true, (97893/500000)⟩⟩, ⟨.polynomial 37, [84, 40, 23, 19, 28, 80, 60], ⟨168, true, (109313/500000)⟩⟩, ⟨.polynomial 98, [26, 74, 78, 50, 25, 77, 59], ⟨157, true, (61161/500000)⟩⟩, ⟨.polynomial 99, [27, 46, 79, 19, 26, 18, 60], ⟨568, true, (307867/1000000)⟩⟩, ⟨.polynomial 40, [32, 48, 79, 12, 46, 43, 50], ⟨127, true, (256441/1000000)⟩⟩, ⟨.polynomial 44, [14, 37, 80], ⟨14, true, (63463/125000)⟩⟩, ⟨.polynomial 46, [92, 38, 3], ⟨15, true, (411341/1000000)⟩⟩]
def state92 : List Endpoint := [⟨15, true, (411341/1000000)⟩, ⟨14, true, (63463/125000)⟩, ⟨127, true, (256441/1000000)⟩, ⟨568, true, (307867/1000000)⟩, ⟨157, true, (61161/500000)⟩, ⟨168, true, (109313/500000)⟩, ⟨578, true, (97893/500000)⟩, ⟨257, true, (154763/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 47, [93, 18, 37], ⟨59, true, (106291/250000)⟩⟩, ⟨.polynomial 48, [45, 92, 6], ⟨18, true, (12659/25000)⟩⟩, ⟨.polynomial 107, [93, 15, 70], ⟨689, false, (131743/250000)⟩⟩, ⟨.polynomial 108, [21, 71, 80], ⟨78, false, (292619/500000)⟩⟩, ⟨.polynomial 100, [69, 6, 86], ⟨247, false, (263527/500000)⟩⟩, ⟨.polynomial 118, [54, 69, 14], ⟨479, false, (298087/1000000)⟩⟩, ⟨.polynomial 53, [54, 29, 51], ⟨278, true, (425377/1000000)⟩⟩, ⟨.polynomial 54, [16, 67, 84], ⟨278, false, (29749/50000)⟩⟩]
def state93 : List Endpoint := [⟨278, false, (29749/50000)⟩, ⟨278, true, (425377/1000000)⟩, ⟨479, false, (298087/1000000)⟩, ⟨247, false, (263527/500000)⟩, ⟨78, false, (292619/500000)⟩, ⟨689, false, (131743/250000)⟩, ⟨18, true, (12659/25000)⟩, ⟨59, true, (106291/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 59, [55, 29, 59], ⟨469, true, (85151/200000)⟩⟩, ⟨.polynomial 102, [9], ⟨13, true, (411341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [86, 21, 104, 27, 103, 20, 50], ⟨567, true, (55827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 97, 55, 28, 44, 54, 91], ⟨678, true, (183011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [87, 98, 56, 29, 30, 97, 91], ⟨679, true, (107831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [88, 99, 57, 30, 49, 42, 91], ⟨689, true, (195273/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [87, 96, 53, 30, 13, 97, 95], ⟨579, true, (16753/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [86, 19, 54, 108, 112, 46, 50], ⟨247, true, (390811/1000000)⟩⟩]
def state94 : List Endpoint := [⟨247, true, (390811/1000000)⟩, ⟨579, true, (16753/125000)⟩, ⟨689, true, (195273/500000)⟩, ⟨679, true, (107831/1000000)⟩, ⟨678, true, (183011/1000000)⟩, ⟨567, true, (55827/500000)⟩, ⟨13, true, (411341/1000000)⟩, ⟨469, true, (85151/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [87, 20, 55, 109, 111, 104, 41], ⟨267, true, (107823/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [87, 2, 35, 110, 111, 58, 8], ⟨467, true, (184231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 6, 109, 60, 116, 50, 108], ⟨236, true, (134247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [15, 7, 110, 61, 111, 98, 97], ⟨169, true, (139713/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [88, 6, 33, 111, 88], ⟨69, false, (392949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [88, 107, 46, 2, 14, 64, 101], ⟨678, true, (36843/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [87, 104, 24, 6, 87], ⟨127, false, (98171/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [88, 105, 25, 7, 88], ⟨147, false, (229243/1000000)⟩⟩]
def state95 : List Endpoint := [⟨147, false, (229243/1000000)⟩, ⟨127, false, (98171/250000)⟩, ⟨678, true, (36843/200000)⟩, ⟨69, false, (392949/1000000)⟩, ⟨169, true, (139713/1000000)⟩, ⟨236, true, (134247/1000000)⟩, ⟨467, true, (184231/1000000)⟩, ⟨267, true, (107823/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨147, false, (229243/1000000)⟩, ⟨127, false, (98171/250000)⟩, ⟨678, true, (36843/200000)⟩, ⟨69, false, (392949/1000000)⟩, ⟨169, true, (139713/1000000)⟩, ⟨236, true, (134247/1000000)⟩, ⟨467, true, (184231/1000000)⟩, ⟨267, true, (107823/1000000)⟩, ⟨247, true, (390811/1000000)⟩, ⟨689, true, (195273/500000)⟩, ⟨679, true, (107831/1000000)⟩, ⟨567, true, (55827/500000)⟩, ⟨13, true, (411341/1000000)⟩, ⟨469, true, (85151/200000)⟩, ⟨278, false, (29749/50000)⟩, ⟨479, false, (298087/1000000)⟩, ⟨247, false, (263527/500000)⟩, ⟨689, false, (131743/250000)⟩, ⟨18, true, (12659/25000)⟩, ⟨14, true, (63463/125000)⟩, ⟨127, true, (256441/1000000)⟩, ⟨568, true, (307867/1000000)⟩, ⟨157, true, (61161/500000)⟩, ⟨578, true, (97893/500000)⟩, ⟨257, true, (154763/1000000)⟩, ⟨347, true, (308119/1000000)⟩, ⟨279, true, (37703/200000)⟩, ⟨369, true, (155179/1000000)⟩, ⟨69, true, (256523/1000000)⟩, ⟨356, true, (210267/1000000)⟩, ⟨269, true, (188041/1000000)⟩, ⟨129, true, (112279/1000000)⟩, ⟨38, true, (131403/1000000)⟩, ⟨479, true, (67993/500000)⟩, ⟨268, true, (135711/1000000)⟩, ⟨149, true, (1043/10000)⟩, ⟨29, true, (112233/1000000)⟩, ⟨569, true, (22039/62500)⟩, ⟨146, true, (422629/1000000)⟩, ⟨389, true, (13337/31250)⟩, ⟨245, true, (53327/125000)⟩, ⟨78, true, (211167/500000)⟩, ⟨124, true, (152271/200000)⟩, ⟨89, true, (761163/1000000)⟩, ⟨27, true, (139663/1000000)⟩, ⟨17, true, (196019/1000000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨389, false, (5138764493741/7843750000000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 25, 26, 27, 28, 30, 31, 32, 33, 36, 37, 38, 39, 43, 44, 45, 47, 48, 50, 51, 52, 53, 55, 57, 59, 60, 62, 63, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [16, 6, 7, 75, 82, 19, 45], ⟨16, true, (12251/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [17, 7, 8, 76, 43, 21], ⟨126, true, (40201/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [18, 8, 9, 77, 56, 2], ⟨146, false, (23319/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [19, 9, 10, 78, 56, 18], ⟨469, false, (595123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 17, 34, 79, 80, 77, 43], ⟨368, true, (25683/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 38, 31, 13, 81, 78, 44], ⟨378, true, (241827/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [57, 27, 40, 80, 50, 85, 47], ⟨67, true, (1847/12500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 16, 37, 41, 47, 77, 76], ⟨456, true, (241651/1000000)⟩⟩]
def state96 : List Endpoint := [⟨456, true, (241651/1000000)⟩, ⟨67, true, (1847/12500)⟩, ⟨378, true, (241827/1000000)⟩, ⟨368, true, (25683/200000)⟩, ⟨469, false, (595123/1000000)⟩, ⟨146, false, (23319/40000)⟩, ⟨126, true, (40201/200000)⟩, ⟨16, true, (12251/62500)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 41, 79, 33, 80, 46, 12], ⟨167, true, (147931/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [56, 72, 80, 3, 21, 27, 87], ⟨17, true, (196867/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 1, 16, 78, 93, 92, 91], ⟨27, true, (140197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 2, 17, 79, 80, 78, 48], ⟨579, true, (8401/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 78, 35, 34, 41, 84, 7], ⟨367, true, (22351/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [30, 76, 23, 15, 41, 56], ⟨79, true, (201023/1000000)⟩⟩, ⟨.polynomial 63, [7, 24], ⟨89, true, (762441/1000000)⟩⟩, ⟨.polynomial 64, [22, 6], ⟨124, true, (190651/250000)⟩⟩]
def state97 : List Endpoint := [⟨124, true, (190651/250000)⟩, ⟨89, true, (762441/1000000)⟩, ⟨79, true, (201023/1000000)⟩, ⟨367, true, (22351/200000)⟩, ⟨579, true, (8401/62500)⟩, ⟨27, true, (140197/1000000)⟩, ⟨17, true, (196867/1000000)⟩, ⟨167, true, (147931/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 65, [23, 26], ⟨249, true, (90313/125000)⟩⟩, ⟨.polynomial 66, [24, 27], ⟨289, true, (90313/125000)⟩⟩, ⟨.polynomial 71, [11, 95, 20], ⟨78, true, (16999/40000)⟩⟩, ⟨.polynomial 115, [75, 5, 82], ⟨78, false, (72809/125000)⟩⟩, ⟨.polynomial 74, [25, 27, 7], ⟨237, true, (14153/40000)⟩⟩, ⟨.polynomial 75, [26, 51, 48], ⟨239, true, (477467/1000000)⟩⟩, ⟨.polynomial 0, [97, 96, 14], ⟨245, true, (427651/1000000)⟩⟩, ⟨.polynomial 116, [77, 98, 21], ⟨146, false, (58249/100000)⟩⟩]
def state98 : List Endpoint := [⟨146, false, (58249/100000)⟩, ⟨245, true, (427651/1000000)⟩, ⟨239, true, (477467/1000000)⟩, ⟨237, true, (14153/40000)⟩, ⟨78, false, (72809/125000)⟩, ⟨78, true, (16999/40000)⟩, ⟨289, true, (90313/125000)⟩, ⟨249, true, (90313/125000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 77, [48, 50, 12], ⟨259, true, (238847/500000)⟩⟩, ⟨.polynomial 79, [32, 59, 27], ⟨278, true, (427749/1000000)⟩⟩, ⟨.polynomial 80, [20, 97, 89], ⟨389, true, (427827/1000000)⟩⟩, ⟨.polynomial 103, [95, 33, 18], ⟨146, true, (212581/500000)⟩⟩, ⟨.polynomial 82, [34, 61, 38], ⟨469, true, (26753/62500)⟩⟩, ⟨.polynomial 84, [40, 17, 39], ⟨569, true, (353901/1000000)⟩⟩, ⟨.polynomial 117, [114, 15, 66, 62, 91], ⟨28, true, (104247/1000000)⟩⟩, ⟨.polynomial 2, [114, 62, 113, 14, 85], ⟨29, true, (281/2500)⟩⟩]
def state99 : List Endpoint := [⟨29, true, (281/2500)⟩, ⟨28, true, (104247/1000000)⟩, ⟨569, true, (353901/1000000)⟩, ⟨469, true, (26753/62500)⟩, ⟨146, true, (212581/500000)⟩, ⟨389, true, (427827/1000000)⟩, ⟨278, true, (427749/1000000)⟩, ⟨259, true, (238847/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨29, true, (281/2500)⟩, ⟨28, true, (104247/1000000)⟩, ⟨569, true, (353901/1000000)⟩, ⟨469, true, (26753/62500)⟩, ⟨146, true, (212581/500000)⟩, ⟨389, true, (427827/1000000)⟩, ⟨278, true, (427749/1000000)⟩, ⟨259, true, (238847/500000)⟩, ⟨146, false, (58249/100000)⟩, ⟨245, true, (427651/1000000)⟩, ⟨239, true, (477467/1000000)⟩, ⟨237, true, (14153/40000)⟩, ⟨78, false, (72809/125000)⟩, ⟨78, true, (16999/40000)⟩, ⟨289, true, (90313/125000)⟩, ⟨249, true, (90313/125000)⟩, ⟨124, true, (190651/250000)⟩, ⟨89, true, (762441/1000000)⟩, ⟨579, true, (8401/62500)⟩, ⟨27, true, (140197/1000000)⟩, ⟨17, true, (196867/1000000)⟩, ⟨456, true, (241651/1000000)⟩, ⟨67, true, (1847/12500)⟩, ⟨378, true, (241827/1000000)⟩, ⟨368, true, (25683/200000)⟩, ⟨469, false, (595123/1000000)⟩, ⟨16, true, (12251/62500)⟩, ⟨127, false, (98171/250000)⟩, ⟨678, true, (36843/200000)⟩, ⟨69, false, (392949/1000000)⟩, ⟨169, true, (139713/1000000)⟩, ⟨467, true, (184231/1000000)⟩, ⟨267, true, (107823/1000000)⟩, ⟨247, true, (390811/1000000)⟩, ⟨689, true, (195273/500000)⟩, ⟨679, true, (107831/1000000)⟩, ⟨278, false, (29749/50000)⟩, ⟨247, false, (263527/500000)⟩, ⟨689, false, (131743/250000)⟩, ⟨127, true, (256441/1000000)⟩, ⟨279, true, (37703/200000)⟩, ⟨69, true, (256523/1000000)⟩, ⟨269, true, (188041/1000000)⟩, ⟨129, true, (112279/1000000)⟩, ⟨149, true, (1043/10000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 46, 48, 49, 52, 58, 60, 62, 63, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 85, [16, 32, 72, 39, 37], ⟨126, true, (10063/50000)⟩⟩, ⟨.polynomial 104, [10, 45, 17, 67, 51], ⟨145, true, (32951/250000)⟩⟩, ⟨.polynomial 112, [18, 66, 45, 0, 51], ⟨149, true, (52263/500000)⟩⟩, ⟨.polynomial 113, [81, 37, 77, 45, 32], ⟨268, true, (27387/200000)⟩⟩, ⟨.polynomial 86, [81, 38, 78, 7, 33], ⟨468, true, (96869/500000)⟩⟩, ⟨.polynomial 11, [38, 68, 11, 70, 32], ⟨478, true, (9693/50000)⟩⟩, ⟨.polynomial 105, [39, 68, 46, 71, 33], ⟨479, true, (68601/500000)⟩⟩, ⟨.polynomial 12, [8, 12, 24, 80, 53], ⟨38, true, (65891/500000)⟩⟩]
def state100 : List Endpoint := [⟨38, true, (65891/500000)⟩, ⟨479, true, (68601/500000)⟩, ⟨478, true, (9693/50000)⟩, ⟨468, true, (96869/500000)⟩, ⟨268, true, (27387/200000)⟩, ⟨149, true, (52263/500000)⟩, ⟨145, true, (32951/250000)⟩, ⟨126, true, (10063/50000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 15, [8, 69, 83, 22, 61], ⟨129, true, (112439/1000000)⟩⟩, ⟨.polynomial 106, [50, 69, 26, 44, 47], ⟨79, true, (50321/250000)⟩⟩, ⟨.polynomial 88, [83, 51, 15, 88, 20, 84, 56], ⟨36, true, (61637/500000)⟩⟩, ⟨.polynomial 25, [20, 1, 77, 30, 26, 87, 58], ⟨47, true, (220867/1000000)⟩⟩, ⟨.polynomial 90, [44, 29, 47, 13, 52, 86, 24], ⟨269, true, (38107/200000)⟩⟩, ⟨.polynomial 93, [87, 53, 47, 32, 30, 45, 49], ⟨69, true, (129831/500000)⟩⟩, ⟨.polynomial 32, [75, 3, 31, 83, 89, 38, 68], ⟨369, true, (155703/1000000)⟩⟩, ⟨.polynomial 95, [47, 12, 50, 31, 2, 80, 23], ⟨279, true, (190943/1000000)⟩⟩]
def state101 : List Endpoint := [⟨279, true, (190943/1000000)⟩, ⟨369, true, (155703/1000000)⟩, ⟨69, true, (129831/500000)⟩, ⟨269, true, (38107/200000)⟩, ⟨47, true, (220867/1000000)⟩, ⟨36, true, (61637/500000)⟩, ⟨79, true, (50321/250000)⟩, ⟨129, true, (112439/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 96, [89, 9, 21, 49, 26, 10, 62], ⟨347, true, (310921/1000000)⟩⟩, ⟨.polynomial 98, [26, 79, 83, 56, 24, 82, 67], ⟨157, true, (12327/100000)⟩⟩, ⟨.polynomial 99, [27, 52, 84, 14, 25, 13, 68], ⟨568, true, (310669/1000000)⟩⟩, ⟨.polynomial 40, [35, 54, 84, 6, 52, 49, 44], ⟨127, true, (2597/10000)⟩⟩, ⟨.polynomial 44, [8, 40, 85], ⟨14, true, (255367/500000)⟩⟩, ⟨.polynomial 47, [97, 11, 39], ⟨59, true, (4287/10000)⟩⟩, ⟨.polynomial 107, [96, 8, 75], ⟨689, false, (523833/1000000)⟩⟩, ⟨.polynomial 108, [13, 76, 83], ⟨78, false, (582211/1000000)⟩⟩]
def state102 : List Endpoint := [⟨78, false, (582211/1000000)⟩, ⟨689, false, (523833/1000000)⟩, ⟨59, true, (4287/10000)⟩, ⟨14, true, (255367/500000)⟩, ⟨127, true, (2597/10000)⟩, ⟨568, true, (310669/1000000)⟩, ⟨157, true, (12327/100000)⟩, ⟨347, true, (310921/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 100, [75, 4, 89], ⟨247, false, (104759/200000)⟩⟩, ⟨.polynomial 53, [57, 21, 53], ⟨278, true, (428973/1000000)⟩⟩, ⟨.polynomial 59, [57, 19, 61], ⟨469, true, (26829/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 96, 53, 16, 17, 95, 89], ⟨679, true, (54129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [87, 97, 54, 17, 45, 33, 89], ⟨689, true, (391323/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [86, 94, 49, 17, 7, 95, 93], ⟨579, true, (134461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [86, 12, 50, 106, 110, 39, 46], ⟨247, true, (195743/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [87, 13, 51, 107, 109, 102, 30], ⟨267, true, (21651/200000)⟩⟩]
def state103 : List Endpoint := [⟨267, true, (21651/200000)⟩, ⟨247, true, (195743/500000)⟩, ⟨579, true, (134461/1000000)⟩, ⟨689, true, (391323/1000000)⟩, ⟨679, true, (54129/500000)⟩, ⟨469, true, (26829/62500)⟩, ⟨278, true, (428973/1000000)⟩, ⟨247, false, (104759/200000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨267, true, (21651/200000)⟩, ⟨247, true, (195743/500000)⟩, ⟨579, true, (134461/1000000)⟩, ⟨689, true, (391323/1000000)⟩, ⟨679, true, (54129/500000)⟩, ⟨469, true, (26829/62500)⟩, ⟨278, true, (428973/1000000)⟩, ⟨247, false, (104759/200000)⟩, ⟨78, false, (582211/1000000)⟩, ⟨689, false, (523833/1000000)⟩, ⟨14, true, (255367/500000)⟩, ⟨127, true, (2597/10000)⟩, ⟨568, true, (310669/1000000)⟩, ⟨347, true, (310921/1000000)⟩, ⟨279, true, (190943/1000000)⟩, ⟨369, true, (155703/1000000)⟩, ⟨69, true, (129831/500000)⟩, ⟨269, true, (38107/200000)⟩, ⟨79, true, (50321/250000)⟩, ⟨129, true, (112439/1000000)⟩, ⟨38, true, (65891/500000)⟩, ⟨479, true, (68601/500000)⟩, ⟨268, true, (27387/200000)⟩, ⟨149, true, (52263/500000)⟩, ⟨126, true, (10063/50000)⟩, ⟨29, true, (281/2500)⟩, ⟨569, true, (353901/1000000)⟩, ⟨146, true, (212581/500000)⟩, ⟨389, true, (427827/1000000)⟩, ⟨245, true, (427651/1000000)⟩, ⟨237, true, (14153/40000)⟩, ⟨78, true, (16999/40000)⟩, ⟨27, true, (140197/1000000)⟩, ⟨17, true, (196867/1000000)⟩, ⟨456, true, (241651/1000000)⟩, ⟨67, true, (1847/12500)⟩, ⟨378, true, (241827/1000000)⟩, ⟨678, true, (36843/200000)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 28, 29, 31, 32, 34, 36, 37, 41, 43, 45, 51, 52, 53, 54, 55, 60, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [47, 2, 18, 65, 66, 34, 5], ⟨467, true, (185719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 38, 64, 36, 70, 31, 63], ⟨236, true, (134663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [10, 39, 65, 37, 66, 53, 52], ⟨169, true, (28041/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [48, 6, 19, 66, 48], ⟨68, false, (22551/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [49, 7, 20, 67, 49], ⟨69, false, (98043/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 63, 29, 3, 11, 41, 57], ⟨678, true, (92863/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [49, 60, 17, 7, 49], ⟨127, false, (392009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [50, 61, 18, 8, 50], ⟨147, false, (225309/1000000)⟩⟩]
def state104 : List Endpoint := [⟨147, false, (225309/1000000)⟩, ⟨127, false, (392009/1000000)⟩, ⟨678, true, (92863/500000)⟩, ⟨69, false, (98043/250000)⟩, ⟨68, false, (22551/100000)⟩, ⟨169, true, (28041/200000)⟩, ⟨236, true, (134663/1000000)⟩, ⟨467, true, (185719/1000000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [15, 7, 8, 69, 76, 18, 41], ⟨16, true, (12361/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [16, 8, 9, 70, 52, 1], ⟨146, false, (36233/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [52, 15, 27, 71, 72, 69, 38], ⟨368, true, (64263/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 32, 25, 12, 73, 70, 39], ⟨378, true, (4851/20000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [52, 24, 34, 72, 44, 77, 43], ⟨67, true, (7421/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 16, 30, 35, 42, 69, 68], ⟨456, true, (242409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 35, 71, 27, 72, 41, 11], ⟨167, true, (37141/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 0, 14, 69, 70, 68, 41], ⟨579, true, (134853/1000000)⟩⟩]
def state105 : List Endpoint := [⟨579, true, (134853/1000000)⟩, ⟨167, true, (37141/250000)⟩, ⟨456, true, (242409/1000000)⟩, ⟨67, true, (7421/50000)⟩, ⟨378, true, (4851/20000)⟩, ⟨368, true, (64263/500000)⟩, ⟨146, false, (36233/62500)⟩, ⟨16, true, (12361/62500)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨579, true, (134853/1000000)⟩, ⟨167, true, (37141/250000)⟩, ⟨456, true, (242409/1000000)⟩, ⟨67, true, (7421/50000)⟩, ⟨378, true, (4851/20000)⟩, ⟨368, true, (64263/500000)⟩, ⟨146, false, (36233/62500)⟩, ⟨16, true, (12361/62500)⟩, ⟨127, false, (392009/1000000)⟩, ⟨678, true, (92863/500000)⟩, ⟨69, false, (98043/250000)⟩, ⟨68, false, (22551/100000)⟩, ⟨236, true, (134663/1000000)⟩, ⟨467, true, (185719/1000000)⟩, ⟨267, true, (21651/200000)⟩, ⟨247, true, (195743/500000)⟩, ⟨689, true, (391323/1000000)⟩, ⟨679, true, (54129/500000)⟩, ⟨247, false, (104759/200000)⟩, ⟨689, false, (523833/1000000)⟩, ⟨127, true, (2597/10000)⟩, ⟨279, true, (190943/1000000)⟩, ⟨369, true, (155703/1000000)⟩, ⟨69, true, (129831/500000)⟩, ⟨269, true, (38107/200000)⟩, ⟨129, true, (112439/1000000)⟩, ⟨38, true, (65891/500000)⟩, ⟨479, true, (68601/500000)⟩, ⟨268, true, (27387/200000)⟩, ⟨149, true, (52263/500000)⟩, ⟨29, true, (281/2500)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨39, false, (10352970909/12600200000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 23, 25, 27, 30, 31, 32, 33, 35, 36, 37, 38, 39, 41, 55, 57, 58, 61, 62, 64, 65, 66, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [19, 37, 17, 9, 11, 34], ⟨78, false, (28989/50000)⟩⟩, ⟨.polynomial 63, [4, 18], ⟨89, true, (95441/125000)⟩⟩, ⟨.polynomial 64, [16, 3], ⟨124, true, (763669/1000000)⟩⟩, ⟨.polynomial 71, [6, 51, 12], ⟨78, true, (213573/500000)⟩⟩, ⟨.polynomial 75, [16, 28, 26], ⟨239, true, (480901/1000000)⟩⟩, ⟨.polynomial 0, [51, 50, 7], ⟨245, true, (428409/1000000)⟩⟩, ⟨.polynomial 79, [20, 34, 15], ⟨278, true, (107729/250000)⟩⟩, ⟨.polynomial 80, [11, 50, 44], ⟨389, true, (8571/20000)⟩⟩]
def state106 : List Endpoint := [⟨389, true, (8571/20000)⟩, ⟨278, true, (107729/250000)⟩, ⟨245, true, (428409/1000000)⟩, ⟨239, true, (480901/1000000)⟩, ⟨78, true, (213573/500000)⟩, ⟨124, true, (763669/1000000)⟩, ⟨89, true, (95441/125000)⟩, ⟨78, false, (28989/50000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 103, [49, 21, 9], ⟨146, true, (427283/1000000)⟩⟩, ⟨.polynomial 82, [22, 36, 26], ⟨469, true, (431179/1000000)⟩⟩, ⟨.polynomial 117, [63, 8, 40, 36, 46], ⟨28, true, (1632/15625)⟩⟩, ⟨.polynomial 85, [8, 25, 57, 31, 29], ⟨126, true, (10197/50000)⟩⟩, ⟨.polynomial 104, [6, 41, 9, 54, 45], ⟨145, true, (66059/500000)⟩⟩, ⟨.polynomial 112, [10, 53, 38, 0, 45], ⟨149, true, (26179/250000)⟩⟩, ⟨.polynomial 86, [65, 30, 62, 4, 24], ⟨468, true, (24381/125000)⟩⟩, ⟨.polynomial 11, [30, 54, 8, 56, 23], ⟨478, true, (97553/500000)⟩⟩]
def state107 : List Endpoint := [⟨478, true, (97553/500000)⟩, ⟨468, true, (24381/125000)⟩, ⟨149, true, (26179/250000)⟩, ⟨145, true, (66059/500000)⟩, ⟨126, true, (10197/50000)⟩, ⟨28, true, (1632/15625)⟩, ⟨469, true, (431179/1000000)⟩, ⟨146, true, (427283/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨478, true, (97553/500000)⟩, ⟨468, true, (24381/125000)⟩, ⟨149, true, (26179/250000)⟩, ⟨126, true, (10197/50000)⟩, ⟨28, true, (1632/15625)⟩, ⟨146, true, (427283/1000000)⟩, ⟨389, true, (8571/20000)⟩, ⟨239, true, (480901/1000000)⟩, ⟨78, true, (213573/500000)⟩, ⟨124, true, (763669/1000000)⟩, ⟨89, true, (95441/125000)⟩, ⟨78, false, (28989/50000)⟩, ⟨579, true, (134853/1000000)⟩, ⟨368, true, (64263/500000)⟩, ⟨146, false, (36233/62500)⟩, ⟨16, true, (12361/62500)⟩, ⟨236, true, (134663/1000000)⟩, ⟨267, true, (21651/200000)⟩, ⟨679, true, (54129/500000)⟩, ⟨689, false, (523833/1000000)⟩, ⟨279, true, (190943/1000000)⟩, ⟨69, true, (129831/500000)⟩, ⟨289, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 4, 5, 7, 8, 11, 12, 13, 14, 15, 16, 21, 22, 23, 28, 30, 33, 35, 37, 39, 47, 51, 53, 54, 55, 57, 60, 61, 63, 64, 65, 66, 67, 68] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 106, [21, 24, 10, 18, 19], ⟨79, true, (101947/500000)⟩⟩, ⟨.polynomial 88, [31, 22, 7, 36, 8, 32, 23], ⟨36, true, (7753/62500)⟩⟩, ⟨.polynomial 90, [19, 12, 20, 6, 22, 33, 13], ⟨269, true, (38539/200000)⟩⟩, ⟨.polynomial 32, [28, 1, 13, 31, 35, 16, 26], ⟨369, true, (78069/500000)⟩⟩, ⟨.polynomial 95, [21, 6, 22, 13, 1, 31, 18], ⟨279, true, (193073/1000000)⟩⟩, ⟨.polynomial 41, [3, 20, 33], ⟨13, true, (51853/125000)⟩⟩, ⟨.polynomial 45, [40, 37, 7], ⟨48, true, (47631/125000)⟩⟩, ⟨.polynomial 47, [40, 6, 19], ⟨59, true, (431747/1000000)⟩⟩]
def state108 : List Endpoint := [⟨59, true, (431747/1000000)⟩, ⟨48, true, (47631/125000)⟩, ⟨13, true, (51853/125000)⟩, ⟨279, true, (193073/1000000)⟩, ⟨369, true, (78069/500000)⟩, ⟨269, true, (38539/200000)⟩, ⟨36, true, (7753/62500)⟩, ⟨79, true, (101947/500000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 49, [24, 11, 36], ⟨123, true, (431603/1000000)⟩⟩, ⟨.polynomial 50, [25, 6, 5], ⟨239, true, (60437/125000)⟩⟩, ⟨.polynomial 58, [37, 10, 36], ⟨148, true, (190553/500000)⟩⟩]
def state109 : List Endpoint := [⟨148, true, (190553/500000)⟩, ⟨239, true, (60437/125000)⟩, ⟨123, true, (431603/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-51853/125000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-47631/125000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-95441/125000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-431747/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-60437/125000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-431603/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-763669/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-190553/500000),[])]
def factor8 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-38539/200000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-193073/1000000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-213573/500000),[])]
def factor13 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-427283/1000000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state109, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (51853/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((51853/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (47631/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((47631/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (95441/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((95441/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (431747/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((431747/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (60437/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((60437/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (431603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((431603/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (763669/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((763669/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (190553/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((190553/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (38539/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((38539/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (193073/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((193073/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (213573/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((213573/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (427283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((427283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(153433/500000)), ((31/251),(15363/40000)), ((61609/100000),(220/251)), ((504553/1000000),(220/251)), ((61609/100000),(220/251)), ((346657/500000),(220/251)), ((20197/62500),(110777/200000)), ((43301/200000),(223619/500000)), ((158289/500000),(110777/200000)), ((550651/1000000),(156699/200000)), ((217779/250000),1), ((31/251),(495389/1000000)), ((31/251),(38391/100000)), ((887033/1000000),1)]

def box0 : Box := [((31/251),(161273/500000)), ((31/251),(52473/125000)), ((72527/125000),(220/251)), ((504553/1000000),(220/251)), ((61609/100000),(220/251)), ((128409/200000),(220/251)), ((78161/250000),(110777/200000)), ((43301/200000),(228873/500000)), ((306501/1000000),(110777/200000)), ((536111/1000000),(156699/200000)), ((217779/250000),1), ((31/251),(495447/1000000)), ((31/251),(38391/100000)), ((887033/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(201609/500000)⟩, ⟨1,3,true,(504553/1000000)⟩, ⟨1,11,false,(495447/1000000)⟩, ⟨2,0,false,(161273/500000)⟩, ⟨2,10,true,(217779/250000)⟩, ⟨2,13,true,(887033/1000000)⟩, ⟨3,4,true,(61609/100000)⟩, ⟨3,12,false,(38391/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(161273/500000)), ((31/251),(15363/40000)), ((24637/40000),(220/251)), ((504553/1000000),(220/251)), ((61609/100000),(220/251)), ((346657/500000),(220/251)), ((1581/5000),(110777/200000)), ((43301/200000),(228873/500000)), ((158289/500000),(110777/200000)), ((536111/1000000),(156699/200000)), ((217779/250000),1), ((31/251),(495389/1000000)), ((31/251),(38391/100000)), ((887033/1000000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(392999/1000000)⟩, ⟨4,2,true,(607001/1000000)⟩, ⟨5,1,false,(15363/40000)⟩, ⟨5,2,true,(24637/40000)⟩, ⟨6,5,true,(346657/500000)⟩, ⟨7,11,false,(495389/1000000)⟩, ⟨8,6,true,(1581/5000)⟩, ⟨9,8,true,(158289/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨10,9,true,(136547/250000)⟩, ⟨11,6,true,(20197/62500)⟩, ⟨12,9,true,(550651/1000000)⟩, ⟨13,7,false,(112303/250000)⟩, ⟨14,2,true,(61609/100000)⟩, ⟨2,0,false,(153433/500000)⟩, ⟨15,7,false,(223619/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state109, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR hQRS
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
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
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  exact coordinate_bounds p hbox hs hstate109


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-123670262599/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1800257792309/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-7683820551609/62750000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-21588990441/200000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((365849065797/31375000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-166035463/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1529398879563/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((2577455047587/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-184067607601/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-28304822703/200000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4118825271/20000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((46347734087/627500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-7960636047587/50200000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-17320746277/200000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2383141226603/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6811261937/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66247197/125500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (27498023/251000000)⟩, ⟨128, true, (48331041656187/125500000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5836018269363/12550000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (5260016187/15625000000)⟩, ⟨17, true, (3823154217/31250000000)⟩, ⟨16, true, (487818141/3906250000)⟩, ⟨58, true, (1378382247/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (24153/62500)⟩, ⟨45, true, (6106637827/31500500000)⟩, ⟨39, true, (9922905284453/25100000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨29, true, (27498023/251000000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (1161379629/6300100000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (6594284530637/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((6594284530637/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25393161883/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25393161883/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (15761060746151/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((15761060746151/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (5138720371/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5138720371/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52254621809/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52254621809/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (5138720371/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((5138720371/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2055539503/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2055539503/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (15761777849973/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((15761777849973/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52255073107/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52255073107/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25393862173/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25393862173/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (2638742334071/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((2638742334071/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6811261937/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6811261937/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (61609/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-61609/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (66247197/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-66247197/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (27498023/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-27498023/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (48331041656187/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-48331041656187/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5836018269363/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5836018269363/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (5260016187/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-5260016187/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,7) false (3823154217/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-3823154217/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (487818141/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-487818141/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (1378382247/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-1378382247/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (24153/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-24153/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (6106637827/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-6106637827/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (9922905284453/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-9922905284453/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (61609/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-61609/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (27498023/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-27498023/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (6751149/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-6751149/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (1161379629/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-1161379629/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,2,3,1,8⟩
def clause : Clause := [[(-1,[239, 189]), (-1,[129, 389]), (1,[289, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 8 2 4 5 9
def clause : Clause := [[(-1,[245, 89]), (-1,[459, 28]), (-1,[259, 48]), (1,[249, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 7 0 6 8 9
def clause : Clause := [[(-1,[68, 279]), (-1,[689, 27]), (-1,[89, 267]), (1,[69, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    signed_clause hs C101.terms (by simpa [C101.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 71, 47], ⟨13, true, (310881/1000000)⟩⟩, ⟨.polynomial 1, [74, 71, 35], ⟨15, true, (15417/50000)⟩⟩, ⟨.polynomial 2, [62, 58, 44], ⟨245, true, (294113/1000000)⟩⟩, ⟨.polynomial 3, [64, 59, 63, 60, 14], ⟨126, true, (171649/1000000)⟩⟩, ⟨.polynomial 4, [64, 59, 62, 60, 15], ⟨269, true, (1441/10000)⟩⟩, ⟨.polynomial 5, [86, 52, 85, 53, 27], ⟨356, true, (43407/250000)⟩⟩, ⟨.polynomial 6, [65, 41, 64, 43, 16], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [94, 1, 88, 63, 21], ⟨56, true, (59299/500000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (59299/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨356, true, (43407/250000)⟩, ⟨269, true, (1441/10000)⟩, ⟨126, true, (171649/1000000)⟩, ⟨245, true, (294113/1000000)⟩, ⟨15, true, (15417/50000)⟩, ⟨13, true, (310881/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [91, 52, 73, 71, 12], ⟨38, true, (107883/1000000)⟩⟩, ⟨.polynomial 9, [92, 35, 76, 60, 24], ⟨268, true, (107883/1000000)⟩⟩, ⟨.polynomial 10, [73, 38, 64, 54, 14], ⟨138, true, (38047/250000)⟩⟩, ⟨.polynomial 11, [89, 39, 79, 55, 26], ⟨139, true, (155443/1000000)⟩⟩, ⟨.polynomial 12, [90, 37, 77, 57, 14], ⟨79, true, (20167/125000)⟩⟩, ⟨.polynomial 13, [75, 38, 64, 58, 15], ⟨279, true, (72053/500000)⟩⟩, ⟨.polynomial 14, [72, 47, 67, 53, 20], ⟨149, true, (19849/200000)⟩⟩, ⟨.polynomial 15, [44, 96, 60, 13, 3, 88, 32], ⟨137, true, (76083/500000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (76083/500000)⟩, ⟨149, true, (19849/200000)⟩, ⟨279, true, (72053/500000)⟩, ⟨79, true, (20167/125000)⟩, ⟨139, true, (155443/1000000)⟩, ⟨138, true, (38047/250000)⟩, ⟨268, true, (107883/1000000)⟩, ⟨38, true, (107883/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [41, 97, 60, 89, 61, 88, 33], ⟨378, true, (187787/1000000)⟩⟩, ⟨.polynomial 17, [54, 89, 47, 94, 53, 90, 36], ⟨478, true, (12829/100000)⟩⟩, ⟨.polynomial 18, [43, 10, 44, 91, 45, 90, 35], ⟨678, true, (23537/200000)⟩⟩, ⟨.polynomial 19, [2, 87, 44, 18, 64, 88, 21], ⟨17, true, (123713/1000000)⟩⟩, ⟨.polynomial 20, [17, 7, 59, 104, 78, 93, 26], ⟨47, true, (160217/1000000)⟩⟩, ⟨.polynomial 21, [71, 88, 59, 12, 68, 95, 37], ⟨346, true, (139627/1000000)⟩⟩, ⟨.polynomial 22, [89, 77, 48, 109, 87, 78, 29], ⟨69, true, (34799/200000)⟩⟩, ⟨.polynomial 23, [98, 12, 90, 73, 97, 70, 45], ⟨468, true, (135141/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (135141/1000000)⟩, ⟨69, true, (34799/200000)⟩, ⟨346, true, (139627/1000000)⟩, ⟨47, true, (160217/1000000)⟩, ⟨17, true, (123713/1000000)⟩, ⟨678, true, (23537/200000)⟩, ⟨478, true, (12829/100000)⟩, ⟨378, true, (187787/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 71, 80, 74, 84, 72, 37], ⟨456, true, (2533/12500)⟩⟩, ⟨.polynomial 25, [85, 9, 77, 75, 84, 72, 38], ⟨467, true, (67569/500000)⟩⟩, ⟨.polynomial 26, [54, 106, 91, 73, 94, 72, 42], ⟨369, true, (131659/1000000)⟩⟩, ⟨.polynomial 27, [88, 72, 64, 89, 86, 15, 30], ⟨127, true, (16411/100000)⟩⟩, ⟨.polynomial 28, [109, 65, 101, 78, 107, 71, 49], ⟨357, true, (187049/1000000)⟩⟩, ⟨.polynomial 29, [102, 65, 95, 72, 101, 66, 50], ⟨578, true, (16783/125000)⟩⟩, ⟨.polynomial 30, [118, 64, 91, 103, 116, 71, 51], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 31, [94, 62, 75, 27, 82, 78, 43], ⟨168, true, (201/1250)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (201/1250)⟩, ⟨257, true, (131659/1000000)⟩, ⟨578, true, (16783/125000)⟩, ⟨357, true, (187049/1000000)⟩, ⟨127, true, (16411/100000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨467, true, (67569/500000)⟩, ⟨456, true, (2533/12500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [115, 59, 97, 84, 114, 13, 36], ⟨67, true, (99761/1000000)⟩⟩, ⟨.polynomial 33, [94, 60, 18, 85, 86, 7, 42], ⟨167, true, (101057/1000000)⟩⟩, ⟨.polynomial 34, [114, 11, 7], ⟨39, true, (199327/500000)⟩⟩, ⟨.polynomial 35, [110, 102, 11], ⟨48, true, (321141/1000000)⟩⟩, ⟨.polynomial 36, [109, 16, 70], ⟨15, true, (309713/1000000)⟩⟩, ⟨.polynomial 37, [110, 24, 69], ⟨59, true, (43417/125000)⟩⟩, ⟨.polynomial 38, [109, 105, 6], ⟨18, true, (378681/1000000)⟩⟩, ⟨.polynomial 39, [6, 106, 20], ⟨78, true, (155223/500000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (155223/500000)⟩, ⟨18, true, (378681/1000000)⟩, ⟨59, true, (43417/125000)⟩, ⟨15, true, (309713/1000000)⟩, ⟨48, true, (321141/1000000)⟩, ⟨39, true, (199327/500000)⟩, ⟨167, true, (101057/1000000)⟩, ⟨67, true, (99761/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [104, 96, 34], ⟨235, true, (89907/250000)⟩⟩, ⟨.polynomial 41, [105, 37, 88], ⟨123, true, (357649/1000000)⟩⟩, ⟨.polynomial 42, [106, 37, 15], ⟨239, true, (368759/1000000)⟩⟩, ⟨.polynomial 43, [103, 99, 18], ⟨245, true, (2429/6250)⟩⟩, ⟨.polynomial 44, [13, 30, 76], ⟨259, true, (73753/200000)⟩⟩, ⟨.polynomial 45, [97, 35, 26], ⟨278, true, (39821/125000)⟩⟩, ⟨.polynomial 46, [32, 50, 71], ⟨278, false, (639389/1000000)⟩⟩, ⟨.polynomial 47, [18, 92, 79], ⟨359, true, (373049/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (373049/1000000)⟩, ⟨278, false, (639389/1000000)⟩, ⟨278, true, (39821/125000)⟩, ⟨259, true, (73753/200000)⟩, ⟨245, true, (2429/6250)⟩, ⟨239, true, (368759/1000000)⟩, ⟨123, true, (357649/1000000)⟩, ⟨235, true, (89907/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨359, true, (373049/1000000)⟩, ⟨278, false, (639389/1000000)⟩, ⟨278, true, (39821/125000)⟩, ⟨259, true, (73753/200000)⟩, ⟨245, true, (2429/6250)⟩, ⟨239, true, (368759/1000000)⟩, ⟨123, true, (357649/1000000)⟩, ⟨235, true, (89907/250000)⟩, ⟨78, true, (155223/500000)⟩, ⟨18, true, (378681/1000000)⟩, ⟨59, true, (43417/125000)⟩, ⟨15, true, (309713/1000000)⟩, ⟨48, true, (321141/1000000)⟩, ⟨39, true, (199327/500000)⟩, ⟨167, true, (101057/1000000)⟩, ⟨168, true, (201/1250)⟩, ⟨257, true, (131659/1000000)⟩, ⟨578, true, (16783/125000)⟩, ⟨357, true, (187049/1000000)⟩, ⟨127, true, (16411/100000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨467, true, (67569/500000)⟩, ⟨456, true, (2533/12500)⟩, ⟨69, true, (34799/200000)⟩, ⟨346, true, (139627/1000000)⟩, ⟨47, true, (160217/1000000)⟩, ⟨17, true, (123713/1000000)⟩, ⟨478, true, (12829/100000)⟩, ⟨378, true, (187787/1000000)⟩, ⟨149, true, (19849/200000)⟩, ⟨279, true, (72053/500000)⟩, ⟨79, true, (20167/125000)⟩, ⟨38, true, (107883/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨356, true, (43407/250000)⟩, ⟨126, true, (171649/1000000)⟩, ⟨13, true, (310881/1000000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66247197/125500000)⟩, ⟨289, true, (347/500)⟩, ⟨129, true, (27498023/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5836018269363/12550000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (487818141/3906250000)⟩, ⟨58, true, (1378382247/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (24153/62500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨29, true, (27498023/251000000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 33, 34, 35, 39, 41, 42, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 81, 82, 85, 87, 88, 89, 91, 93, 95, 96, 97, 98, 99, 101, 104, 105, 106, 108, 109, 111, 113, 115, 116, 119, 120, 121, 123, 124, 128, 129, 130, 131, 132, 133, 134, 136, 137] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [28, 73, 61], ⟨389, true, (373787/1000000)⟩⟩, ⟨.polynomial 49, [69, 22, 15], ⟨146, true, (65839/200000)⟩⟩, ⟨.polynomial 50, [70, 29, 67], ⟨148, true, (31429/100000)⟩⟩, ⟨.polynomial 51, [24, 36, 65], ⟨469, true, (331377/1000000)⟩⟩, ⟨.polynomial 52, [16, 64], ⟨248, true, (156129/1000000)⟩⟩, ⟨.polynomial 53, [12, 53], ⟨234, true, (138873/1000000)⟩⟩, ⟨.polynomial 54, [6, 45], ⟨589, true, (72033/500000)⟩⟩, ⟨.polynomial 55, [4, 44], ⟨489, true, (152861/1000000)⟩⟩]
def state6 : List Endpoint := [⟨489, true, (152861/1000000)⟩, ⟨589, true, (72033/500000)⟩, ⟨234, true, (138873/1000000)⟩, ⟨248, true, (156129/1000000)⟩, ⟨469, true, (331377/1000000)⟩, ⟨148, true, (31429/100000)⟩, ⟨146, true, (65839/200000)⟩, ⟨389, true, (373787/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 32, 100, 102, 99, 26, 79], ⟨567, true, (103849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [67, 83, 98, 103, 21, 85, 6], ⟨468, true, (156329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 84, 99, 104, 41, 83, 74], ⟨679, true, (102629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 85, 100, 105, 97, 10, 74], ⟨689, true, (355413/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [69, 80, 38, 37, 22, 81, 78], ⟨579, true, (31103/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 80, 39, 104, 112, 93, 48], ⟨267, true, (52041/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 81, 40, 105, 26, 84, 11], ⟨478, true, (156329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [68, 2, 46, 106, 116, 19, 97], ⟨247, true, (364279/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (364279/1000000)⟩, ⟨478, true, (156329/1000000)⟩, ⟨267, true, (52041/500000)⟩, ⟨579, true, (31103/250000)⟩, ⟨689, true, (355413/1000000)⟩, ⟨679, true, (102629/1000000)⟩, ⟨468, true, (156329/1000000)⟩, ⟨567, true, (103849/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [69, 3, 47, 107, 108, 38, 12], ⟨467, true, (153391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 32, 104, 106, 119, 23, 102], ⟨236, true, (62843/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [69, 6, 41, 105, 115, 96], ⟨268, true, (58631/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [70, 7, 42, 106, 109, 12], ⟨568, true, (192719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [70, 94, 55, 2, 22, 48, 85], ⟨678, true, (149437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 95, 56, 3, 99, 20, 84], ⟨689, true, (36213/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 44, 102, 105, 122, 115, 33], ⟨16, true, (84277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 45, 103, 106, 105, 26], ⟨269, true, (78697/500000)⟩⟩]
def state8 : List Endpoint := [⟨269, true, (78697/500000)⟩, ⟨16, true, (84277/500000)⟩, ⟨689, true, (36213/100000)⟩, ⟨678, true, (149437/1000000)⟩, ⟨568, true, (192719/1000000)⟩, ⟨268, true, (58631/500000)⟩, ⟨236, true, (62843/500000)⟩, ⟨467, true, (153391/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [72, 46, 104, 107, 71, 96], ⟨146, false, (149647/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [73, 47, 105, 108, 71, 94], ⟨469, false, (301553/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [73, 94, 45, 10, 73], ⟨127, false, (26201/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [74, 95, 46, 11, 21, 104], ⟨347, true, (234121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [75, 96, 47, 12, 110, 57], ⟨479, true, (114883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 25, 5, 112, 114, 105, 28], ⟨368, true, (15349/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 1, 60, 14, 115, 106, 29], ⟨378, true, (209697/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [75, 11, 12, 111, 129, 122, 39], ⟨67, true, (3681/31250)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (3681/31250)⟩, ⟨378, true, (209697/1000000)⟩, ⟨368, true, (15349/125000)⟩, ⟨479, true, (114883/1000000)⟩, ⟨347, true, (234121/1000000)⟩, ⟨127, false, (26201/62500)⟩, ⟨469, false, (301553/500000)⟩, ⟨146, false, (149647/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨67, true, (3681/31250)⟩, ⟨378, true, (209697/1000000)⟩, ⟨368, true, (15349/125000)⟩, ⟨479, true, (114883/1000000)⟩, ⟨347, true, (234121/1000000)⟩, ⟨127, false, (26201/62500)⟩, ⟨469, false, (301553/500000)⟩, ⟨146, false, (149647/250000)⟩, ⟨269, true, (78697/500000)⟩, ⟨16, true, (84277/500000)⟩, ⟨689, true, (36213/100000)⟩, ⟨678, true, (149437/1000000)⟩, ⟨268, true, (58631/500000)⟩, ⟨236, true, (62843/500000)⟩, ⟨467, true, (153391/1000000)⟩, ⟨247, true, (364279/1000000)⟩, ⟨478, true, (156329/1000000)⟩, ⟨267, true, (52041/500000)⟩, ⟨579, true, (31103/250000)⟩, ⟨679, true, (102629/1000000)⟩, ⟨468, true, (156329/1000000)⟩, ⟨567, true, (103849/1000000)⟩, ⟨489, true, (152861/1000000)⟩, ⟨248, true, (156129/1000000)⟩, ⟨146, true, (65839/200000)⟩, ⟨278, false, (639389/1000000)⟩, ⟨278, true, (39821/125000)⟩, ⟨245, true, (2429/6250)⟩, ⟨239, true, (368759/1000000)⟩, ⟨18, true, (378681/1000000)⟩, ⟨39, true, (199327/500000)⟩, ⟨168, true, (201/1250)⟩, ⟨257, true, (131659/1000000)⟩, ⟨578, true, (16783/125000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨47, true, (160217/1000000)⟩, ⟨149, true, (19849/200000)⟩, ⟨279, true, (72053/500000)⟩, ⟨79, true, (20167/125000)⟩, ⟨38, true, (107883/1000000)⟩, ⟨356, true, (43407/250000)⟩, ⟨126, true, (171649/1000000)⟩, ⟨13, true, (310881/1000000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66247197/125500000)⟩, ⟨289, true, (347/500)⟩, ⟨129, true, (27498023/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5836018269363/12550000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨29, true, (27498023/251000000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 30, 33, 34, 36, 37, 41, 45, 47, 48, 49, 52, 57, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 123, 124, 126, 127, 128, 129, 131, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [25, 11, 12, 17, 95, 38, 88], ⟨69, true, (53547/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [26, 12, 13, 18, 83, 70, 69], ⟨169, true, (63573/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [49, 12, 10, 14, 29, 77, 76], ⟨456, true, (43029/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [50, 70, 40, 29, 30, 78, 77], ⟨457, true, (7773/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 7, 80, 8, 81, 28, 2], ⟨167, true, (129731/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [50, 72, 81, 6, 47, 34, 95], ⟨17, true, (8379/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [51, 73, 82, 7, 45, 63], ⟨78, false, (600889/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [52, 74, 83, 8, 37, 95], ⟨79, true, (40457/250000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (40457/250000)⟩, ⟨78, false, (600889/1000000)⟩, ⟨17, true, (8379/50000)⟩, ⟨167, true, (129731/1000000)⟩, ⟨457, true, (7773/62500)⟩, ⟨456, true, (43029/200000)⟩, ⟨169, true, (63573/500000)⟩, ⟨69, true, (53547/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [53, 75, 84, 9, 95, 55], ⟨278, false, (301547/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [54, 76, 85, 10, 37, 90], ⟨279, true, (787/5000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [17, 5, 24, 83, 109, 108, 107], ⟨27, true, (133311/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [17, 30, 14, 25, 97, 52, 93], ⟨127, true, (44167/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 82, 45, 84, 52, 89, 14], ⟨367, true, (52869/500000)⟩⟩, ⟨.polynomial 56, [13, 32], ⟨89, true, (727271/1000000)⟩⟩, ⟨.polynomial 57, [31, 9], ⟨124, true, (740663/1000000)⟩⟩, ⟨.polynomial 58, [32, 34], ⟨249, true, (713561/1000000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (713561/1000000)⟩, ⟨124, true, (740663/1000000)⟩, ⟨89, true, (727271/1000000)⟩, ⟨367, true, (52869/500000)⟩, ⟨127, true, (44167/200000)⟩, ⟨27, true, (133311/1000000)⟩, ⟨279, true, (787/5000)⟩, ⟨278, false, (301547/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [33, 35], ⟨289, true, (713561/1000000)⟩⟩, ⟨.polynomial 60, [110, 17, 4], ⟨37, true, (31653/100000)⟩⟩, ⟨.polynomial 61, [111, 17, 52], ⟨39, true, (438847/1000000)⟩⟩, ⟨.polynomial 62, [111, 108, 39], ⟨48, true, (342329/1000000)⟩⟩, ⟨.polynomial 63, [55, 12, 23], ⟨49, true, (6827/15625)⟩⟩, ⟨.polynomial 64, [78, 110, 31], ⟨69, false, (84273/200000)⟩⟩, ⟨.polynomial 65, [35, 63, 99], ⟨123, true, (78067/200000)⟩⟩, ⟨.polynomial 66, [36, 40, 10], ⟨237, true, (167753/500000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (167753/500000)⟩, ⟨123, true, (78067/200000)⟩, ⟨69, false, (84273/200000)⟩, ⟨49, true, (6827/15625)⟩, ⟨48, true, (342329/1000000)⟩, ⟨39, true, (438847/1000000)⟩, ⟨37, true, (31653/100000)⟩, ⟨289, true, (713561/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [37, 32, 58], ⟨239, true, (414739/1000000)⟩⟩, ⟨.polynomial 2, [110, 108, 22], ⟨245, true, (80229/200000)⟩⟩, ⟨.polynomial 68, [58, 16, 44], ⟨259, true, (413471/1000000)⟩⟩, ⟨.polynomial 69, [68, 39, 58], ⟨128, true, (449711/1000000)⟩⟩, ⟨.polynomial 70, [45, 40, 39], ⟨278, true, (370781/1000000)⟩⟩, ⟨.polynomial 71, [30, 105, 96], ⟨389, true, (395697/1000000)⟩⟩, ⟨.polynomial 72, [103, 46, 100], ⟨148, true, (342329/1000000)⟩⟩, ⟨.polynomial 73, [45, 34, 50], ⟨469, true, (370903/1000000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (370903/1000000)⟩, ⟨148, true, (342329/1000000)⟩, ⟨389, true, (395697/1000000)⟩, ⟨278, true, (370781/1000000)⟩, ⟨128, true, (449711/1000000)⟩, ⟨259, true, (413471/1000000)⟩, ⟨245, true, (80229/200000)⟩, ⟨239, true, (414739/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨469, true, (370903/1000000)⟩, ⟨148, true, (342329/1000000)⟩, ⟨389, true, (395697/1000000)⟩, ⟨278, true, (370781/1000000)⟩, ⟨128, true, (449711/1000000)⟩, ⟨259, true, (413471/1000000)⟩, ⟨245, true, (80229/200000)⟩, ⟨239, true, (414739/1000000)⟩, ⟨237, true, (167753/500000)⟩, ⟨123, true, (78067/200000)⟩, ⟨69, false, (84273/200000)⟩, ⟨49, true, (6827/15625)⟩, ⟨48, true, (342329/1000000)⟩, ⟨39, true, (438847/1000000)⟩, ⟨37, true, (31653/100000)⟩, ⟨289, true, (713561/1000000)⟩, ⟨249, true, (713561/1000000)⟩, ⟨124, true, (740663/1000000)⟩, ⟨89, true, (727271/1000000)⟩, ⟨127, true, (44167/200000)⟩, ⟨27, true, (133311/1000000)⟩, ⟨278, false, (301547/500000)⟩, ⟨78, false, (600889/1000000)⟩, ⟨17, true, (8379/50000)⟩, ⟨167, true, (129731/1000000)⟩, ⟨457, true, (7773/62500)⟩, ⟨169, true, (63573/500000)⟩, ⟨69, true, (53547/250000)⟩, ⟨378, true, (209697/1000000)⟩, ⟨368, true, (15349/125000)⟩, ⟨127, false, (26201/62500)⟩, ⟨469, false, (301553/500000)⟩, ⟨146, false, (149647/250000)⟩, ⟨16, true, (84277/500000)⟩, ⟨689, true, (36213/100000)⟩, ⟨678, true, (149437/1000000)⟩, ⟨236, true, (62843/500000)⟩, ⟨247, true, (364279/1000000)⟩, ⟨267, true, (52041/500000)⟩, ⟨579, true, (31103/250000)⟩, ⟨679, true, (102629/1000000)⟩, ⟨567, true, (103849/1000000)⟩, ⟨489, true, (152861/1000000)⟩, ⟨248, true, (156129/1000000)⟩, ⟨149, true, (19849/200000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66247197/125500000)⟩, ⟨129, true, (27498023/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5836018269363/12550000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 30, 31, 33, 34, 37, 38, 39, 41, 42, 43, 45, 47, 49, 50, 51, 53, 54, 55, 68, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 121, 122, 123, 124, 126, 128, 129, 130, 131, 132] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [74, 41, 24], ⟨156, true, (16329/50000)⟩⟩, ⟨.polynomial 75, [42, 40, 41], ⟨569, true, (33089/100000)⟩⟩, ⟨.polynomial 76, [98, 85, 97, 18, 57], ⟨29, true, (13823/125000)⟩⟩, ⟨.polynomial 77, [12, 46, 90, 20, 53], ⟨234, true, (156523/1000000)⟩⟩, ⟨.polynomial 3, [21, 88, 90, 89, 60], ⟨126, true, (558/3125)⟩⟩, ⟨.polynomial 78, [11, 49, 22, 81, 59], ⟨145, true, (124009/1000000)⟩⟩, ⟨.polynomial 6, [43, 50, 22, 81, 61], ⟨479, true, (116959/1000000)⟩⟩, ⟨.polynomial 79, [98, 41, 95, 7, 17], ⟨468, true, (40447/250000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (40447/250000)⟩, ⟨479, true, (116959/1000000)⟩, ⟨145, true, (124009/1000000)⟩, ⟨126, true, (558/3125)⟩, ⟨234, true, (156523/1000000)⟩, ⟨29, true, (13823/125000)⟩, ⟨569, true, (33089/100000)⟩, ⟨156, true, (16329/50000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [45, 80, 11, 83, 38], ⟨478, true, (163067/1000000)⟩⟩, ⟨.polynomial 8, [102, 11, 27, 96, 58], ⟨38, true, (125737/1000000)⟩⟩, ⟨.polynomial 9, [103, 44, 98, 25, 69], ⟨268, true, (60081/500000)⟩⟩, ⟨.polynomial 81, [8, 81, 100, 26, 70], ⟨129, true, (1733/15625)⟩⟩, ⟨.polynomial 12, [25, 81, 30, 90, 59], ⟨79, true, (43177/250000)⟩⟩, ⟨.polynomial 82, [20, 83, 1, 15, 62], ⟨139, true, (22761/125000)⟩⟩, ⟨.polynomial 13, [21, 83, 29, 92, 61], ⟨279, true, (167107/1000000)⟩⟩, ⟨.polynomial 14, [31, 88, 3, 91, 66], ⟨149, true, (25457/250000)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (25457/250000)⟩, ⟨279, true, (167107/1000000)⟩, ⟨139, true, (22761/125000)⟩, ⟨79, true, (43177/250000)⟩, ⟨129, true, (1733/15625)⟩, ⟨268, true, (60081/500000)⟩, ⟨38, true, (125737/1000000)⟩, ⟨478, true, (163067/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [103, 43, 18, 110, 23, 104, 65], ⟨36, true, (108717/1000000)⟩⟩, ⟨.polynomial 20, [23, 4, 93, 37, 33, 107, 68], ⟨47, true, (196603/1000000)⟩⟩, ⟨.polynomial 84, [24, 36, 94, 111, 23, 30, 72], ⟨58, true, (505753/1000000)⟩⟩, ⟨.polynomial 85, [57, 37, 59, 112, 4, 107, 41], ⟨269, true, (170211/1000000)⟩⟩, ⟨.polynomial 86, [100, 108, 19, 10, 99, 1, 80], ⟨356, true, (19309/100000)⟩⟩, ⟨.polynomial 87, [92, 17, 99, 38, 7, 58, 75], ⟨137, true, (21359/125000)⟩⟩, ⟨.polynomial 88, [110, 7, 56, 42, 40, 60, 43], ⟨69, true, (7229/31250)⟩⟩, ⟨.polynomial 24, [29, 102, 107, 105, 109, 103, 81], ⟨456, true, (108861/500000)⟩⟩]
def state16 : List Endpoint := [⟨456, true, (108861/500000)⟩, ⟨69, true, (7229/31250)⟩, ⟨137, true, (21359/125000)⟩, ⟨356, true, (19309/100000)⟩, ⟨269, true, (170211/1000000)⟩, ⟨58, true, (505753/1000000)⟩, ⟨47, true, (196603/1000000)⟩, ⟨36, true, (108717/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [110, 2, 62, 106, 61, 103, 82], ⟨467, true, (79327/500000)⟩⟩, ⟨.polynomial 26, [95, 8, 43, 104, 114, 54, 85], ⟨369, true, (145271/1000000)⟩⟩, ⟨.polynomial 89, [43, 55, 27, 62, 69, 105, 76], ⟨346, true, (179031/1000000)⟩⟩, ⟨.polynomial 90, [31, 105, 97, 35, 15, 55, 76], ⟨137, true, (181047/1000000)⟩⟩, ⟨.polynomial 28, [120, 103, 118, 110, 42, 22, 93], ⟨357, true, (24177/125000)⟩⟩, ⟨.polynomial 91, [67, 13, 69, 46, 9, 104, 61], ⟨279, true, (85569/500000)⟩⟩, ⟨.polynomial 92, [117, 23, 32, 67, 37, 21, 79], ⟨347, true, (10161/40000)⟩⟩, ⟨.polynomial 93, [127, 29, 42, 115, 28, 7, 85], ⟨56, true, (44789/250000)⟩⟩]
def state17 : List Endpoint := [⟨56, true, (44789/250000)⟩, ⟨347, true, (10161/40000)⟩, ⟨279, true, (85569/500000)⟩, ⟨357, true, (24177/125000)⟩, ⟨137, true, (181047/1000000)⟩, ⟨346, true, (179031/1000000)⟩, ⟨369, true, (145271/1000000)⟩, ⟨467, true, (79327/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [128, 106, 49, 122, 127, 57, 97], ⟨257, true, (8831/62500)⟩⟩, ⟨.polynomial 94, [45, 72, 75, 123, 51, 58, 97], ⟨578, true, (177537/1000000)⟩⟩, ⟨.polynomial 31, [121, 60, 36, 29, 49, 113, 91], ⟨168, true, (197667/1000000)⟩⟩, ⟨.polynomial 95, [41, 106, 111, 54, 40, 110, 89], ⟨157, true, (54933/500000)⟩⟩, ⟨.polynomial 32, [129, 76, 54, 74, 33, 71, 85], ⟨67, true, (117813/1000000)⟩⟩, ⟨.polynomial 96, [43, 71, 113, 26, 42, 29, 91], ⟨568, true, (127403/500000)⟩⟩, ⟨.polynomial 97, [55, 78, 113, 18, 75, 64, 69], ⟨127, true, (5727/25000)⟩⟩, ⟨.polynomial 34, [22, 16, 13], ⟨39, true, (121329/250000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (121329/250000)⟩, ⟨127, true, (5727/25000)⟩, ⟨568, true, (127403/500000)⟩, ⟨67, true, (117813/1000000)⟩, ⟨157, true, (54933/500000)⟩, ⟨168, true, (197667/1000000)⟩, ⟨578, true, (177537/1000000)⟩, ⟨257, true, (8831/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨39, true, (121329/250000)⟩, ⟨127, true, (5727/25000)⟩, ⟨568, true, (127403/500000)⟩, ⟨67, true, (117813/1000000)⟩, ⟨157, true, (54933/500000)⟩, ⟨168, true, (197667/1000000)⟩, ⟨578, true, (177537/1000000)⟩, ⟨257, true, (8831/62500)⟩, ⟨56, true, (44789/250000)⟩, ⟨347, true, (10161/40000)⟩, ⟨279, true, (85569/500000)⟩, ⟨357, true, (24177/125000)⟩, ⟨137, true, (181047/1000000)⟩, ⟨346, true, (179031/1000000)⟩, ⟨369, true, (145271/1000000)⟩, ⟨467, true, (79327/500000)⟩, ⟨456, true, (108861/500000)⟩, ⟨69, true, (7229/31250)⟩, ⟨356, true, (19309/100000)⟩, ⟨47, true, (196603/1000000)⟩, ⟨36, true, (108717/1000000)⟩, ⟨149, true, (25457/250000)⟩, ⟨79, true, (43177/250000)⟩, ⟨129, true, (1733/15625)⟩, ⟨268, true, (60081/500000)⟩, ⟨38, true, (125737/1000000)⟩, ⟨478, true, (163067/1000000)⟩, ⟨468, true, (40447/250000)⟩, ⟨479, true, (116959/1000000)⟩, ⟨145, true, (124009/1000000)⟩, ⟨126, true, (558/3125)⟩, ⟨569, true, (33089/100000)⟩, ⟨389, true, (395697/1000000)⟩, ⟨289, true, (713561/1000000)⟩, ⟨249, true, (713561/1000000)⟩, ⟨124, true, (740663/1000000)⟩, ⟨89, true, (727271/1000000)⟩, ⟨27, true, (133311/1000000)⟩, ⟨278, false, (301547/500000)⟩, ⟨17, true, (8379/50000)⟩, ⟨167, true, (129731/1000000)⟩, ⟨457, true, (7773/62500)⟩, ⟨378, true, (209697/1000000)⟩, ⟨469, false, (301553/500000)⟩, ⟨16, true, (84277/500000)⟩, ⟨678, true, (149437/1000000)⟩, ⟨236, true, (62843/500000)⟩, ⟨267, true, (52041/500000)⟩, ⟨579, true, (31103/250000)⟩, ⟨679, true, (102629/1000000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 42, 55, 56, 57, 58, 60, 61, 63, 64, 65, 68, 71, 73, 75, 76, 78, 79, 80, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 98, [19, 39, 79], ⟨14, true, (457183/1000000)⟩⟩, ⟨.polynomial 35, [93, 90, 28], ⟨48, true, (86947/250000)⟩⟩, ⟨.polynomial 36, [93, 41, 6], ⟨15, true, (185223/500000)⟩⟩, ⟨.polynomial 37, [94, 25, 51], ⟨59, true, (9753/25000)⟩⟩, ⟨.polynomial 38, [48, 93, 9], ⟨18, true, (459221/1000000)⟩⟩, ⟨.polynomial 39, [8, 94, 50], ⟨78, true, (1441/4000)⟩⟩, ⟨.polynomial 41, [52, 36, 89], ⟨123, true, (198623/500000)⟩⟩, ⟨.polynomial 43, [94, 93, 23], ⟨245, true, (201861/500000)⟩⟩]
def state19 : List Endpoint := [⟨245, true, (201861/500000)⟩, ⟨123, true, (198623/500000)⟩, ⟨78, true, (1441/4000)⟩, ⟨18, true, (459221/1000000)⟩, ⟨59, true, (9753/25000)⟩, ⟨15, true, (185223/500000)⟩, ⟨48, true, (86947/250000)⟩, ⟨14, true, (457183/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 99, [15, 9, 12], ⟨125, true, (240121/500000)⟩⟩, ⟨.polynomial 44, [16, 19, 57], ⟨259, true, (218423/500000)⟩⟩, ⟨.polynomial 45, [57, 34, 55], ⟨278, true, (373681/1000000)⟩⟩, ⟨.polynomial 100, [20, 23, 90], ⟨134, true, (66009/125000)⟩⟩, ⟨.polynomial 49, [91, 27, 52], ⟨146, true, (76277/200000)⟩⟩, ⟨.polynomial 50, [92, 39, 90], ⟨148, true, (349067/1000000)⟩⟩, ⟨.polynomial 51, [29, 42, 63], ⟨469, true, (189121/500000)⟩⟩, ⟨.polynomial 52, [13, 88], ⟨248, true, (42271/250000)⟩⟩]
def state20 : List Endpoint := [⟨248, true, (42271/250000)⟩, ⟨469, true, (189121/500000)⟩, ⟨148, true, (349067/1000000)⟩, ⟨146, true, (76277/200000)⟩, ⟨134, true, (66009/125000)⟩, ⟨278, true, (373681/1000000)⟩, ⟨259, true, (218423/500000)⟩, ⟨125, true, (240121/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [2, 66], ⟨489, true, (10611/62500)⟩⟩, ⟨.polynomial 101, [14], ⟨13, true, (185223/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [90, 31, 110, 38, 109, 29, 59], ⟨567, true, (54407/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [90, 102, 63, 39, 17, 104, 5], ⟨468, true, (171083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [91, 103, 64, 40, 42, 102, 96], ⟨679, true, (104231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [92, 104, 65, 41, 57, 53, 96], ⟨689, true, (371969/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [92, 101, 61, 41, 18, 102, 100], ⟨579, true, (4053/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [91, 27, 62, 114, 120, 15, 58], ⟨247, true, (187861/500000)⟩⟩]
def state21 : List Endpoint := [⟨247, true, (187861/500000)⟩, ⟨579, true, (4053/31250)⟩, ⟨689, true, (371969/1000000)⟩, ⟨679, true, (104231/1000000)⟩, ⟨468, true, (171083/1000000)⟩, ⟨567, true, (54407/500000)⟩, ⟨13, true, (185223/500000)⟩, ⟨489, true, (10611/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [92, 28, 63, 115, 119, 110, 54], ⟨267, true, (3283/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [93, 29, 64, 116, 23, 106, 11], ⟨478, true, (21437/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [93, 28, 115, 34, 116, 104, 101], ⟨169, true, (65509/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [93, 4, 49, 118, 119, 43, 12], ⟨467, true, (165831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [93, 33, 117, 72, 126, 21, 116], ⟨236, true, (8161/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [93, 7, 46, 118, 93], ⟨69, false, (205763/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [94, 8, 47, 119, 124, 63], ⟨268, true, (12137/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [94, 114, 61, 2, 20, 73, 108], ⟨678, true, (164123/1000000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (164123/1000000)⟩, ⟨268, true, (12137/100000)⟩, ⟨69, false, (205763/500000)⟩, ⟨236, true, (8161/62500)⟩, ⟨467, true, (165831/1000000)⟩, ⟨169, true, (65509/500000)⟩, ⟨478, true, (21437/125000)⟩, ⟨267, true, (3283/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [93, 48, 118, 119, 128, 31, 29], ⟨16, true, (23503/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [94, 49, 119, 120, 68, 24], ⟨126, true, (90407/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [95, 50, 120, 121, 68, 24], ⟨269, true, (170373/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [96, 51, 121, 122, 95, 64], ⟨146, false, (299257/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [96, 115, 37, 12, 96], ⟨127, false, (407773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [97, 116, 38, 13, 71, 58], ⟨479, true, (59681/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [97, 23, 3, 125, 126, 123, 70], ⟨368, true, (125117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [98, 1, 49, 15, 127, 124, 71], ⟨378, true, (44551/200000)⟩⟩]
def state23 : List Endpoint := [⟨378, true, (44551/200000)⟩, ⟨368, true, (125117/1000000)⟩, ⟨479, true, (59681/500000)⟩, ⟨127, false, (407773/1000000)⟩, ⟨146, false, (299257/500000)⟩, ⟨269, true, (170373/1000000)⟩, ⟨126, true, (90407/500000)⟩, ⟨16, true, (23503/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨378, true, (44551/200000)⟩, ⟨368, true, (125117/1000000)⟩, ⟨479, true, (59681/500000)⟩, ⟨127, false, (407773/1000000)⟩, ⟨146, false, (299257/500000)⟩, ⟨269, true, (170373/1000000)⟩, ⟨126, true, (90407/500000)⟩, ⟨16, true, (23503/125000)⟩, ⟨678, true, (164123/1000000)⟩, ⟨268, true, (12137/100000)⟩, ⟨69, false, (205763/500000)⟩, ⟨236, true, (8161/62500)⟩, ⟨467, true, (165831/1000000)⟩, ⟨169, true, (65509/500000)⟩, ⟨478, true, (21437/125000)⟩, ⟨267, true, (3283/31250)⟩, ⟨247, true, (187861/500000)⟩, ⟨689, true, (371969/1000000)⟩, ⟨679, true, (104231/1000000)⟩, ⟨468, true, (171083/1000000)⟩, ⟨567, true, (54407/500000)⟩, ⟨13, true, (185223/500000)⟩, ⟨489, true, (10611/62500)⟩, ⟨248, true, (42271/250000)⟩, ⟨146, true, (76277/200000)⟩, ⟨134, true, (66009/125000)⟩, ⟨278, true, (373681/1000000)⟩, ⟨245, true, (201861/500000)⟩, ⟨78, true, (1441/4000)⟩, ⟨18, true, (459221/1000000)⟩, ⟨39, true, (121329/250000)⟩, ⟨568, true, (127403/500000)⟩, ⟨157, true, (54933/500000)⟩, ⟨168, true, (197667/1000000)⟩, ⟨578, true, (177537/1000000)⟩, ⟨257, true, (8831/62500)⟩, ⟨347, true, (10161/40000)⟩, ⟨279, true, (85569/500000)⟩, ⟨369, true, (145271/1000000)⟩, ⟨69, true, (7229/31250)⟩, ⟨356, true, (19309/100000)⟩, ⟨36, true, (108717/1000000)⟩, ⟨149, true, (25457/250000)⟩, ⟨129, true, (1733/15625)⟩, ⟨38, true, (125737/1000000)⟩, ⟨569, true, (33089/100000)⟩, ⟨124, true, (740663/1000000)⟩, ⟨27, true, (133311/1000000)⟩, ⟨278, false, (301547/500000)⟩, ⟨469, false, (301553/500000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 32, 34, 35, 40, 42, 44, 45, 46, 47, 49, 50, 54, 57, 58, 60, 61, 63, 65, 71, 75, 77, 78, 83, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [57, 31, 9, 85, 47, 90, 28], ⟨67, true, (2126/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [55, 18, 6, 10, 28, 81, 80], ⟨456, true, (44973/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [56, 75, 39, 28, 29, 82, 81], ⟨457, true, (125969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 5, 84, 39, 85, 27, 16], ⟨167, true, (137721/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [56, 77, 85, 4, 25, 33, 93], ⟨17, true, (18833/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [57, 78, 86, 5, 49, 69], ⟨78, false, (119649/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 2, 18, 84, 102, 101, 100], ⟨27, true, (135799/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 3, 19, 85, 86, 84, 52], ⟨579, true, (32491/250000)⟩⟩]
def state24 : List Endpoint := [⟨579, true, (32491/250000)⟩, ⟨27, true, (135799/1000000)⟩, ⟨78, false, (119649/200000)⟩, ⟨17, true, (18833/100000)⟩, ⟨167, true, (137721/1000000)⟩, ⟨457, true, (125969/1000000)⟩, ⟨456, true, (44973/200000)⟩, ⟨67, true, (2126/15625)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [57, 26, 10, 20, 54, 14, 51], ⟨127, true, (116791/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [60, 85, 43, 41, 49, 91, 10], ⟨367, true, (27231/250000)⟩⟩, ⟨.polynomial 56, [9, 28], ⟨89, true, (149429/200000)⟩⟩, ⟨.polynomial 57, [26, 7], ⟨124, true, (749627/1000000)⟩⟩, ⟨.polynomial 58, [27, 30], ⟨249, true, (716137/1000000)⟩⟩, ⟨.polynomial 59, [28, 31], ⟨289, true, (716137/1000000)⟩⟩, ⟨.polynomial 60, [55, 13, 4], ⟨37, true, (70741/200000)⟩⟩, ⟨.polynomial 62, [106, 103, 34], ⟨48, true, (357083/1000000)⟩⟩]
def state25 : List Endpoint := [⟨48, true, (357083/1000000)⟩, ⟨37, true, (70741/200000)⟩, ⟨289, true, (716137/1000000)⟩, ⟨249, true, (716137/1000000)⟩, ⟨124, true, (749627/1000000)⟩, ⟨89, true, (149429/200000)⟩, ⟨367, true, (27231/250000)⟩, ⟨127, true, (116791/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 102, [15, 104, 24], ⟨78, true, (393187/1000000)⟩⟩, ⟨.polynomial 66, [28, 32, 7], ⟨237, true, (86139/250000)⟩⟩, ⟨.polynomial 67, [29, 23, 56], ⟨239, true, (22311/50000)⟩⟩, ⟨.polynomial 2, [105, 104, 17], ⟨245, true, (82173/200000)⟩⟩, ⟨.polynomial 103, [55, 11, 52], ⟨125, true, (60593/125000)⟩⟩, ⟨.polynomial 68, [56, 58, 13], ⟨259, true, (221199/500000)⟩⟩, ⟨.polynomial 69, [28, 31, 55], ⟨128, true, (499851/1000000)⟩⟩, ⟨.polynomial 70, [38, 32, 31], ⟨278, true, (390549/1000000)⟩⟩]
def state26 : List Endpoint := [⟨278, true, (390549/1000000)⟩, ⟨128, true, (499851/1000000)⟩, ⟨259, true, (221199/500000)⟩, ⟨125, true, (60593/125000)⟩, ⟨245, true, (82173/200000)⟩, ⟨239, true, (22311/50000)⟩, ⟨237, true, (86139/250000)⟩, ⟨78, true, (393187/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [24, 105, 97], ⟨389, true, (81751/200000)⟩⟩, ⟨.polynomial 104, [103, 37, 21], ⟨146, true, (49569/125000)⟩⟩, ⟨.polynomial 72, [104, 40, 102], ⟨148, true, (44687/125000)⟩⟩, ⟨.polynomial 73, [39, 29, 45], ⟨469, true, (24339/62500)⟩⟩, ⟨.polynomial 74, [60, 48, 24], ⟨156, true, (356401/1000000)⟩⟩, ⟨.polynomial 75, [49, 21, 47], ⟨569, true, (343009/1000000)⟩⟩, ⟨.polynomial 76, [126, 73, 125, 17, 90], ⟨29, true, (11129/100000)⟩⟩, ⟨.polynomial 3, [19, 116, 117, 10, 92], ⟨126, true, (22851/125000)⟩⟩]
def state27 : List Endpoint := [⟨126, true, (22851/125000)⟩, ⟨29, true, (11129/100000)⟩, ⟨569, true, (343009/1000000)⟩, ⟨156, true, (356401/1000000)⟩, ⟨469, true, (24339/62500)⟩, ⟨148, true, (44687/125000)⟩, ⟨146, true, (49569/125000)⟩, ⟨389, true, (81751/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 4, [118, 10, 19, 117, 93], ⟨269, true, (171577/1000000)⟩⟩, ⟨.polynomial 78, [13, 75, 21, 112, 92], ⟨145, true, (127271/1000000)⟩⟩, ⟨.polynomial 105, [22, 111, 77, 0, 92], ⟨149, true, (51387/500000)⟩⟩, ⟨.polynomial 106, [129, 52, 123, 2, 45], ⟨268, true, (61417/500000)⟩⟩, ⟨.polynomial 79, [127, 53, 124, 8, 46], ⟨468, true, (34413/200000)⟩⟩, ⟨.polynomial 80, [53, 113, 13, 115, 40], ⟨478, true, (174761/1000000)⟩⟩, ⟨.polynomial 107, [54, 113, 75, 116, 41], ⟨479, true, (124721/1000000)⟩⟩, ⟨.polynomial 8, [132, 14, 28, 126, 93], ⟨38, true, (129449/1000000)⟩⟩]
def state28 : List Endpoint := [⟨38, true, (129449/1000000)⟩, ⟨479, true, (124721/1000000)⟩, ⟨478, true, (174761/1000000)⟩, ⟨468, true, (34413/200000)⟩, ⟨268, true, (61417/500000)⟩, ⟨149, true, (51387/500000)⟩, ⟨145, true, (127271/1000000)⟩, ⟨269, true, (171577/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨38, true, (129449/1000000)⟩, ⟨479, true, (124721/1000000)⟩, ⟨478, true, (174761/1000000)⟩, ⟨468, true, (34413/200000)⟩, ⟨268, true, (61417/500000)⟩, ⟨149, true, (51387/500000)⟩, ⟨145, true, (127271/1000000)⟩, ⟨126, true, (22851/125000)⟩, ⟨29, true, (11129/100000)⟩, ⟨569, true, (343009/1000000)⟩, ⟨156, true, (356401/1000000)⟩, ⟨148, true, (44687/125000)⟩, ⟨146, true, (49569/125000)⟩, ⟨389, true, (81751/200000)⟩, ⟨128, true, (499851/1000000)⟩, ⟨259, true, (221199/500000)⟩, ⟨245, true, (82173/200000)⟩, ⟨239, true, (22311/50000)⟩, ⟨237, true, (86139/250000)⟩, ⟨78, true, (393187/1000000)⟩, ⟨48, true, (357083/1000000)⟩, ⟨37, true, (70741/200000)⟩, ⟨289, true, (716137/1000000)⟩, ⟨249, true, (716137/1000000)⟩, ⟨124, true, (749627/1000000)⟩, ⟨89, true, (149429/200000)⟩, ⟨127, true, (116791/500000)⟩, ⟨579, true, (32491/250000)⟩, ⟨27, true, (135799/1000000)⟩, ⟨78, false, (119649/200000)⟩, ⟨17, true, (18833/100000)⟩, ⟨457, true, (125969/1000000)⟩, ⟨456, true, (44973/200000)⟩, ⟨67, true, (2126/15625)⟩, ⟨378, true, (44551/200000)⟩, ⟨368, true, (125117/1000000)⟩, ⟨146, false, (299257/500000)⟩, ⟨16, true, (23503/125000)⟩, ⟨678, true, (164123/1000000)⟩, ⟨236, true, (8161/62500)⟩, ⟨467, true, (165831/1000000)⟩, ⟨169, true, (65509/500000)⟩, ⟨267, true, (3283/31250)⟩, ⟨247, true, (187861/500000)⟩, ⟨689, true, (371969/1000000)⟩, ⟨679, true, (104231/1000000)⟩, ⟨489, true, (10611/62500)⟩, ⟨248, true, (42271/250000)⟩, ⟨134, true, (66009/125000)⟩, ⟨39, true, (121329/250000)⟩, ⟨157, true, (54933/500000)⟩, ⟨69, true, (7229/31250)⟩, ⟨278, false, (301547/500000)⟩, ⟨469, false, (301553/500000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 44, 47, 48, 51, 52, 53, 55, 56, 57, 58, 62, 63, 65, 70, 72, 79, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 81, [8, 78, 93, 22, 68], ⟨129, true, (11141/100000)⟩⟩, ⟨.polynomial 12, [50, 78, 26, 86, 57], ⟨79, true, (91267/500000)⟩⟩, ⟨.polynomial 13, [19, 79, 24, 87, 58], ⟨279, true, (172151/1000000)⟩⟩, ⟨.polynomial 83, [94, 54, 16, 101, 20, 95, 61], ⟨36, true, (115261/1000000)⟩⟩, ⟨.polynomial 20, [20, 2, 87, 32, 27, 98, 64], ⟨47, true, (204819/1000000)⟩⟩, ⟨.polynomial 84, [21, 30, 88, 102, 20, 25, 68], ⟨58, true, (541879/1000000)⟩⟩, ⟨.polynomial 85, [48, 31, 51, 103, 3, 98, 35], ⟨269, true, (17671/100000)⟩⟩, ⟨.polynomial 86, [94, 99, 17, 7, 93, 1, 76], ⟨356, true, (3192/15625)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (3192/15625)⟩, ⟨269, true, (17671/100000)⟩, ⟨58, true, (541879/1000000)⟩, ⟨47, true, (204819/1000000)⟩, ⟨36, true, (115261/1000000)⟩, ⟨279, true, (172151/1000000)⟩, ⟨79, true, (91267/500000)⟩, ⟨129, true, (11141/100000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 88, [100, 5, 52, 36, 33, 50, 60], ⟨69, true, (240451/1000000)⟩⟩, ⟨.polynomial 26, [87, 5, 34, 95, 102, 44, 78], ⟨369, true, (75219/500000)⟩⟩, ⟨.polynomial 89, [34, 45, 21, 49, 57, 96, 69], ⟨346, true, (94159/500000)⟩⟩, ⟨.polynomial 90, [25, 96, 89, 29, 10, 45, 69], ⟨137, true, (191027/1000000)⟩⟩, ⟨.polynomial 28, [108, 94, 106, 60, 33, 18, 85], ⟨357, true, (25137/125000)⟩⟩, ⟨.polynomial 91, [55, 18, 58, 37, 6, 95, 49], ⟨279, true, (35209/200000)⟩⟩, ⟨.polynomial 92, [105, 15, 27, 57, 31, 16, 72], ⟨347, true, (138711/500000)⟩⟩, ⟨.polynomial 30, [115, 65, 39, 109, 114, 46, 88], ⟨257, true, (148851/1000000)⟩⟩]
def state30 : List Endpoint := [⟨257, true, (148851/1000000)⟩, ⟨347, true, (138711/500000)⟩, ⟨279, true, (35209/200000)⟩, ⟨357, true, (25137/125000)⟩, ⟨137, true, (191027/1000000)⟩, ⟨346, true, (94159/500000)⟩, ⟨369, true, (75219/500000)⟩, ⟨69, true, (240451/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 94, [36, 43, 62, 110, 41, 47, 88], ⟨578, true, (188459/1000000)⟩⟩, ⟨.polynomial 31, [108, 58, 30, 24, 39, 103, 83], ⟨168, true, (101933/500000)⟩⟩, ⟨.polynomial 95, [34, 97, 101, 44, 33, 100, 81], ⟨157, true, (115319/1000000)⟩⟩, ⟨.polynomial 96, [35, 63, 102, 23, 34, 22, 82], ⟨568, true, (68561/250000)⟩⟩, ⟨.polynomial 97, [44, 65, 102, 13, 63, 61, 73], ⟨127, true, (238423/1000000)⟩⟩, ⟨.polynomial 98, [16, 51, 103], ⟨14, true, (486149/1000000)⟩⟩, ⟨.polynomial 35, [117, 114, 25], ⟨48, true, (71613/200000)⟩⟩, ⟨.polynomial 36, [117, 53, 4], ⟨15, true, (396649/1000000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (396649/1000000)⟩, ⟨48, true, (71613/200000)⟩, ⟨14, true, (486149/1000000)⟩, ⟨127, true, (238423/1000000)⟩, ⟨568, true, (68561/250000)⟩, ⟨157, true, (115319/1000000)⟩, ⟨168, true, (101933/500000)⟩, ⟨578, true, (188459/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 38, [61, 116, 6], ⟨18, true, (48489/100000)⟩⟩, ⟨.polynomial 108, [117, 16, 93], ⟨689, false, (135761/250000)⟩⟩, ⟨.polynomial 109, [90, 5, 108], ⟨247, false, (34067/62500)⟩⟩, ⟨.polynomial 45, [69, 31, 65], ⟨278, true, (392013/1000000)⟩⟩, ⟨.polynomial 100, [13, 16, 110], ⟨134, true, (561449/1000000)⟩⟩, ⟨.polynomial 50, [111, 31, 109], ⟨148, true, (360761/1000000)⟩⟩, ⟨.polynomial 51, [70, 31, 75], ⟨469, true, (394783/1000000)⟩⟩, ⟨.polynomial 52, [8, 107], ⟨248, true, (174081/1000000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (174081/1000000)⟩, ⟨469, true, (394783/1000000)⟩, ⟨148, true, (360761/1000000)⟩, ⟨134, true, (561449/1000000)⟩, ⟨278, true, (392013/1000000)⟩, ⟨247, false, (34067/62500)⟩, ⟨689, false, (135761/250000)⟩, ⟨18, true, (48489/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨248, true, (174081/1000000)⟩, ⟨469, true, (394783/1000000)⟩, ⟨148, true, (360761/1000000)⟩, ⟨134, true, (561449/1000000)⟩, ⟨278, true, (392013/1000000)⟩, ⟨247, false, (34067/62500)⟩, ⟨689, false, (135761/250000)⟩, ⟨18, true, (48489/100000)⟩, ⟨15, true, (396649/1000000)⟩, ⟨48, true, (71613/200000)⟩, ⟨14, true, (486149/1000000)⟩, ⟨127, true, (238423/1000000)⟩, ⟨568, true, (68561/250000)⟩, ⟨157, true, (115319/1000000)⟩, ⟨168, true, (101933/500000)⟩, ⟨578, true, (188459/1000000)⟩, ⟨257, true, (148851/1000000)⟩, ⟨347, true, (138711/500000)⟩, ⟨279, true, (35209/200000)⟩, ⟨357, true, (25137/125000)⟩, ⟨346, true, (94159/500000)⟩, ⟨369, true, (75219/500000)⟩, ⟨69, true, (240451/1000000)⟩, ⟨356, true, (3192/15625)⟩, ⟨269, true, (17671/100000)⟩, ⟨47, true, (204819/1000000)⟩, ⟨36, true, (115261/1000000)⟩, ⟨79, true, (91267/500000)⟩, ⟨129, true, (11141/100000)⟩, ⟨479, true, (124721/1000000)⟩, ⟨149, true, (51387/500000)⟩, ⟨126, true, (22851/125000)⟩, ⟨569, true, (343009/1000000)⟩, ⟨146, true, (49569/125000)⟩, ⟨389, true, (81751/200000)⟩, ⟨245, true, (82173/200000)⟩, ⟨237, true, (86139/250000)⟩, ⟨78, true, (393187/1000000)⟩, ⟨289, true, (716137/1000000)⟩, ⟨124, true, (749627/1000000)⟩, ⟨89, true, (149429/200000)⟩, ⟨27, true, (135799/1000000)⟩, ⟨78, false, (119649/200000)⟩, ⟨17, true, (18833/100000)⟩, ⟨457, true, (125969/1000000)⟩, ⟨456, true, (44973/200000)⟩, ⟨67, true, (2126/15625)⟩, ⟨378, true, (44551/200000)⟩, ⟨16, true, (23503/125000)⟩, ⟨278, false, (301547/500000)⟩, ⟨469, false, (301553/500000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 30, 31, 33, 37, 39, 41, 44, 45, 48, 50, 51, 54, 56, 57, 60, 61, 62, 63, 64, 65, 66, 69, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 55, [2, 51], ⟨489, true, (21933/125000)⟩⟩, ⟨.polynomial 101, [9], ⟨13, true, (396649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [74, 22, 94, 28, 93, 21, 46], ⟨567, true, (13773/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 86, 51, 29, 12, 88, 5], ⟨468, true, (22139/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 87, 52, 30, 41, 51, 81], ⟨678, true, (34453/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 88, 53, 31, 32, 87, 81], ⟨679, true, (6601/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 89, 54, 32, 46, 40, 81], ⟨689, true, (95483/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 20, 50, 98, 104, 42, 46], ⟨247, true, (11967/31250)⟩⟩]
def state33 : List Endpoint := [⟨247, true, (11967/31250)⟩, ⟨689, true, (95483/250000)⟩, ⟨679, true, (6601/62500)⟩, ⟨678, true, (34453/200000)⟩, ⟨468, true, (22139/125000)⟩, ⟨567, true, (13773/125000)⟩, ⟨13, true, (396649/1000000)⟩, ⟨489, true, (21933/125000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 21, 51, 99, 103, 94, 39], ⟨267, true, (52827/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 22, 52, 100, 101, 54, 42], ⟨467, true, (173401/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [78, 23, 53, 101, 19, 91, 12], ⟨478, true, (44261/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [53, 6, 100, 57, 109, 47, 99], ⟨236, true, (26421/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [54, 7, 101, 58, 102, 88, 87], ⟨169, true, (135303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [78, 6, 35, 102, 78], ⟨69, false, (401563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [79, 7, 36, 103, 108, 52], ⟨268, true, (61433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [77, 60, 101, 102, 111, 25, 23], ⟨16, true, (98097/500000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (98097/500000)⟩, ⟨268, true, (61433/500000)⟩, ⟨69, false, (401563/1000000)⟩, ⟨169, true, (135303/1000000)⟩, ⟨236, true, (26421/200000)⟩, ⟨478, true, (44261/250000)⟩, ⟨467, true, (173401/1000000)⟩, ⟨267, true, (52827/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 95, 27, 8, 77], ⟨127, false, (400551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [22, 7, 8, 104, 56, 28], ⟨126, true, (185983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 19, 42, 105, 106, 103, 52], ⟨368, true, (126503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [79, 20, 43, 106, 80, 49], ⟨146, false, (14897/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [80, 49, 38, 12, 108, 105, 54], ⟨378, true, (115477/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [79, 33, 6, 107, 62, 112, 58], ⟨67, true, (8851/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [77, 15, 46, 7, 57, 103, 102], ⟨456, true, (231509/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [78, 97, 41, 27, 117, 88], ⟨78, false, (298017/500000)⟩⟩]
def state35 : List Endpoint := [⟨78, false, (298017/500000)⟩, ⟨456, true, (231509/1000000)⟩, ⟨67, true, (8851/62500)⟩, ⟨378, true, (115477/500000)⟩, ⟨146, false, (14897/25000)⟩, ⟨368, true, (126503/1000000)⟩, ⟨126, true, (185983/1000000)⟩, ⟨127, false, (400551/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [79, 98, 42, 28, 59, 105, 104], ⟨457, true, (63363/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [79, 54, 107, 42, 108, 58, 12], ⟨167, true, (70999/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [79, 100, 108, 5, 24, 33, 116], ⟨17, true, (196013/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 1, 17, 106, 124, 123, 122], ⟨27, true, (137323/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 2, 18, 107, 108, 106, 60], ⟨579, true, (132019/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [79, 23, 58, 19, 68, 11, 57], ⟨127, true, (59649/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [82, 107, 45, 43, 53, 113, 11], ⟨367, true, (110631/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [37, 105, 25, 26, 53, 71], ⟨79, true, (18649/100000)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (18649/100000)⟩, ⟨367, true, (110631/1000000)⟩, ⟨127, true, (59649/250000)⟩, ⟨579, true, (132019/1000000)⟩, ⟨27, true, (137323/1000000)⟩, ⟨17, true, (196013/1000000)⟩, ⟨167, true, (70999/500000)⟩, ⟨457, true, (63363/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨79, true, (18649/100000)⟩, ⟨367, true, (110631/1000000)⟩, ⟨127, true, (59649/250000)⟩, ⟨579, true, (132019/1000000)⟩, ⟨27, true, (137323/1000000)⟩, ⟨17, true, (196013/1000000)⟩, ⟨167, true, (70999/500000)⟩, ⟨457, true, (63363/500000)⟩, ⟨78, false, (298017/500000)⟩, ⟨456, true, (231509/1000000)⟩, ⟨67, true, (8851/62500)⟩, ⟨378, true, (115477/500000)⟩, ⟨146, false, (14897/25000)⟩, ⟨368, true, (126503/1000000)⟩, ⟨126, true, (185983/1000000)⟩, ⟨127, false, (400551/1000000)⟩, ⟨16, true, (98097/500000)⟩, ⟨268, true, (61433/500000)⟩, ⟨69, false, (401563/1000000)⟩, ⟨169, true, (135303/1000000)⟩, ⟨236, true, (26421/200000)⟩, ⟨478, true, (44261/250000)⟩, ⟨467, true, (173401/1000000)⟩, ⟨267, true, (52827/500000)⟩, ⟨247, true, (11967/31250)⟩, ⟨689, true, (95483/250000)⟩, ⟨679, true, (6601/62500)⟩, ⟨678, true, (34453/200000)⟩, ⟨468, true, (22139/125000)⟩, ⟨567, true, (13773/125000)⟩, ⟨489, true, (21933/125000)⟩, ⟨248, true, (174081/1000000)⟩, ⟨134, true, (561449/1000000)⟩, ⟨689, false, (135761/250000)⟩, ⟨157, true, (115319/1000000)⟩, ⟨168, true, (101933/500000)⟩, ⟨257, true, (148851/1000000)⟩, ⟨279, true, (35209/200000)⟩, ⟨369, true, (75219/500000)⟩, ⟨69, true, (240451/1000000)⟩, ⟨269, true, (17671/100000)⟩, ⟨47, true, (204819/1000000)⟩, ⟨36, true, (115261/1000000)⟩, ⟨129, true, (11141/100000)⟩, ⟨479, true, (124721/1000000)⟩, ⟨149, true, (51387/500000)⟩, ⟨278, false, (301547/500000)⟩, ⟨469, false, (301553/500000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 35, 38, 45, 46, 48, 50, 53, 54, 56, 57, 58, 60, 61, 62, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [10, 26], ⟨89, true, (377041/500000)⟩⟩, ⟨.polynomial 57, [24, 7], ⟨124, true, (377251/500000)⟩⟩, ⟨.polynomial 58, [25, 28], ⟨249, true, (17953/25000)⟩⟩, ⟨.polynomial 59, [26, 29], ⟨289, true, (17953/25000)⟩⟩, ⟨.polynomial 60, [46, 14, 5], ⟨37, true, (91877/250000)⟩⟩, ⟨.polynomial 62, [94, 91, 33], ⟨48, true, (45389/125000)⟩⟩, ⟨.polynomial 63, [47, 6, 50], ⟨49, true, (51603/100000)⟩⟩, ⟨.polynomial 102, [17, 93, 34], ⟨78, true, (406881/1000000)⟩⟩]
def state37 : List Endpoint := [⟨78, true, (406881/1000000)⟩, ⟨49, true, (51603/100000)⟩, ⟨48, true, (45389/125000)⟩, ⟨37, true, (91877/250000)⟩, ⟨289, true, (17953/25000)⟩, ⟨249, true, (17953/25000)⟩, ⟨124, true, (377251/500000)⟩, ⟨89, true, (377041/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 66, [28, 31, 9], ⟨237, true, (34839/100000)⟩⟩, ⟨.polynomial 67, [29, 49, 47], ⟨239, true, (459253/1000000)⟩⟩, ⟨.polynomial 2, [94, 93, 19], ⟨245, true, (417509/1000000)⟩⟩, ⟨.polynomial 110, [69, 13, 87], ⟨247, false, (544899/1000000)⟩⟩, ⟨.polynomial 68, [48, 49, 15], ⟨259, true, (91383/200000)⟩⟩, ⟨.polynomial 69, [27, 30, 48], ⟨128, true, (102543/200000)⟩⟩, ⟨.polynomial 70, [37, 31, 41], ⟨278, true, (80157/200000)⟩⟩, ⟨.polynomial 71, [26, 94, 86], ⟨389, true, (208477/500000)⟩⟩]
def state38 : List Endpoint := [⟨389, true, (208477/500000)⟩, ⟨278, true, (80157/200000)⟩, ⟨128, true, (102543/200000)⟩, ⟨259, true, (91383/200000)⟩, ⟨247, false, (544899/1000000)⟩, ⟨245, true, (417509/1000000)⟩, ⟨239, true, (459253/1000000)⟩, ⟨237, true, (34839/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 104, [92, 38, 22], ⟨146, true, (408399/1000000)⟩⟩, ⟨.polynomial 72, [93, 38, 91], ⟨148, true, (90761/250000)⟩⟩, ⟨.polynomial 73, [40, 62, 44], ⟨469, true, (201869/500000)⟩⟩, ⟨.polynomial 74, [53, 48, 25], ⟨156, true, (367501/1000000)⟩⟩, ⟨.polynomial 75, [49, 23, 46], ⟨569, true, (347819/1000000)⟩⟩, ⟨.polynomial 76, [115, 64, 114, 18, 79], ⟨29, true, (111659/1000000)⟩⟩, ⟨.polynomial 111, [20, 45, 106, 24, 10], ⟨126, true, (187017/1000000)⟩⟩, ⟨.polynomial 78, [12, 68, 21, 100, 80], ⟨145, true, (129011/1000000)⟩⟩]
def state39 : List Endpoint := [⟨145, true, (129011/1000000)⟩, ⟨126, true, (187017/1000000)⟩, ⟨29, true, (111659/1000000)⟩, ⟨569, true, (347819/1000000)⟩, ⟨156, true, (367501/1000000)⟩, ⟨469, true, (201869/500000)⟩, ⟨148, true, (90761/250000)⟩, ⟨146, true, (408399/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 105, [22, 99, 67, 0, 80], ⟨149, true, (51823/500000)⟩⟩, ⟨.polynomial 106, [117, 50, 111, 65, 43], ⟨268, true, (64689/500000)⟩⟩, ⟨.polynomial 79, [115, 51, 112, 7, 44], ⟨468, true, (181957/1000000)⟩⟩, ⟨.polynomial 80, [51, 101, 12, 103, 42], ⟨478, true, (90983/500000)⟩⟩, ⟨.polynomial 107, [52, 101, 65, 104, 43], ⟨479, true, (64893/500000)⟩⟩, ⟨.polynomial 8, [120, 13, 28, 114, 81], ⟨38, true, (131191/1000000)⟩⟩, ⟨.polynomial 81, [8, 102, 117, 26, 92], ⟨129, true, (55869/500000)⟩⟩, ⟨.polynomial 112, [70, 102, 30, 57, 64], ⟨79, true, (187839/1000000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (187839/1000000)⟩, ⟨129, true, (55869/500000)⟩, ⟨38, true, (131191/1000000)⟩, ⟨479, true, (64893/500000)⟩, ⟨478, true, (90983/500000)⟩, ⟨468, true, (181957/1000000)⟩, ⟨268, true, (64689/500000)⟩, ⟨149, true, (51823/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 83, [117, 71, 16, 124, 22, 118, 84], ⟨36, true, (59241/500000)⟩⟩, ⟨.polynomial 20, [22, 1, 110, 37, 30, 121, 87], ⟨47, true, (41961/200000)⟩⟩, ⟨.polynomial 84, [23, 33, 111, 125, 21, 28, 91], ⟨58, true, (17497/31250)⟩⟩, ⟨.polynomial 85, [58, 34, 61, 126, 72, 121, 43], ⟨269, true, (90101/500000)⟩⟩, ⟨.polynomial 86, [117, 122, 16, 6, 116, 1, 99], ⟨356, true, (209273/1000000)⟩⟩, ⟨.polynomial 88, [123, 74, 62, 41, 36, 60, 83], ⟨69, true, (246217/1000000)⟩⟩, ⟨.polynomial 26, [110, 5, 37, 118, 125, 51, 101], ⟨369, true, (152659/1000000)⟩⟩, ⟨.polynomial 89, [37, 52, 21, 59, 70, 119, 92], ⟨346, true, (192417/1000000)⟩⟩]
def state41 : List Endpoint := [⟨346, true, (192417/1000000)⟩, ⟨369, true, (152659/1000000)⟩, ⟨69, true, (246217/1000000)⟩, ⟨356, true, (209273/1000000)⟩, ⟨269, true, (90101/500000)⟩, ⟨58, true, (17497/31250)⟩, ⟨47, true, (41961/200000)⟩, ⟨36, true, (59241/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨346, true, (192417/1000000)⟩, ⟨369, true, (152659/1000000)⟩, ⟨69, true, (246217/1000000)⟩, ⟨356, true, (209273/1000000)⟩, ⟨269, true, (90101/500000)⟩, ⟨47, true, (41961/200000)⟩, ⟨36, true, (59241/500000)⟩, ⟨79, true, (187839/1000000)⟩, ⟨129, true, (55869/500000)⟩, ⟨479, true, (64893/500000)⟩, ⟨478, true, (90983/500000)⟩, ⟨468, true, (181957/1000000)⟩, ⟨268, true, (64689/500000)⟩, ⟨149, true, (51823/500000)⟩, ⟨145, true, (129011/1000000)⟩, ⟨126, true, (187017/1000000)⟩, ⟨29, true, (111659/1000000)⟩, ⟨569, true, (347819/1000000)⟩, ⟨146, true, (408399/1000000)⟩, ⟨389, true, (208477/500000)⟩, ⟨128, true, (102543/200000)⟩, ⟨259, true, (91383/200000)⟩, ⟨245, true, (417509/1000000)⟩, ⟨239, true, (459253/1000000)⟩, ⟨237, true, (34839/100000)⟩, ⟨78, true, (406881/1000000)⟩, ⟨49, true, (51603/100000)⟩, ⟨48, true, (45389/125000)⟩, ⟨37, true, (91877/250000)⟩, ⟨289, true, (17953/25000)⟩, ⟨124, true, (377251/500000)⟩, ⟨89, true, (377041/500000)⟩, ⟨127, true, (59649/250000)⟩, ⟨579, true, (132019/1000000)⟩, ⟨27, true, (137323/1000000)⟩, ⟨17, true, (196013/1000000)⟩, ⟨457, true, (63363/500000)⟩, ⟨456, true, (231509/1000000)⟩, ⟨67, true, (8851/62500)⟩, ⟨378, true, (115477/500000)⟩, ⟨146, false, (14897/25000)⟩, ⟨16, true, (98097/500000)⟩, ⟨169, true, (135303/1000000)⟩, ⟨467, true, (173401/1000000)⟩, ⟨267, true, (52827/500000)⟩, ⟨247, true, (11967/31250)⟩, ⟨689, true, (95483/250000)⟩, ⟨679, true, (6601/62500)⟩, ⟨678, true, (34453/200000)⟩, ⟨489, true, (21933/125000)⟩, ⟨134, true, (561449/1000000)⟩, ⟨157, true, (115319/1000000)⟩, ⟨278, false, (301547/500000)⟩, ⟨469, false, (301553/500000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 42, 43, 44, 45, 47, 49, 50, 51, 52, 56, 59, 62, 63, 64, 65, 66, 67, 70, 72, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 90, [20, 85, 78, 24, 8, 39, 58], ⟨137, true, (194741/1000000)⟩⟩, ⟨.polynomial 28, [97, 83, 95, 51, 29, 15, 74], ⟨357, true, (208401/1000000)⟩⟩, ⟨.polynomial 91, [46, 15, 49, 32, 6, 84, 42], ⟨279, true, (22529/125000)⟩⟩, ⟨.polynomial 92, [94, 12, 22, 48, 26, 13, 61], ⟨347, true, (291283/1000000)⟩⟩, ⟨.polynomial 93, [104, 21, 30, 93, 20, 41, 67], ⟨56, true, (194961/1000000)⟩⟩, ⟨.polynomial 30, [105, 56, 35, 99, 104, 41, 78], ⟨257, true, (151567/1000000)⟩⟩, ⟨.polynomial 94, [33, 39, 55, 100, 37, 42, 78], ⟨578, true, (192683/1000000)⟩⟩, ⟨.polynomial 31, [98, 49, 26, 22, 36, 93, 73], ⟨168, true, (208961/1000000)⟩⟩]
def state42 : List Endpoint := [⟨168, true, (208961/1000000)⟩, ⟨578, true, (192683/1000000)⟩, ⟨257, true, (151567/1000000)⟩, ⟨56, true, (194961/1000000)⟩, ⟨347, true, (291283/1000000)⟩, ⟨279, true, (22529/125000)⟩, ⟨357, true, (208401/1000000)⟩, ⟨137, true, (194741/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 95, [30, 87, 91, 40, 29, 90, 71], ⟨157, true, (7381/62500)⟩⟩, ⟨.polynomial 96, [31, 55, 92, 21, 30, 20, 72], ⟨568, true, (29051/100000)⟩⟩, ⟨.polynomial 97, [40, 57, 92, 14, 55, 52, 63], ⟨127, true, (245827/1000000)⟩⟩, ⟨.polynomial 113, [17, 52, 97], ⟨13, true, (101919/250000)⟩⟩, ⟨.polynomial 98, [17, 47, 94], ⟨14, true, (249409/500000)⟩⟩, ⟨.polynomial 35, [108, 105, 24], ⟨48, true, (367957/1000000)⟩⟩, ⟨.polynomial 36, [108, 49, 5], ⟨15, true, (407109/1000000)⟩⟩, ⟨.polynomial 114, [10, 107, 5], ⟨58, true, (578471/1000000)⟩⟩]
def state43 : List Endpoint := [⟨58, true, (578471/1000000)⟩, ⟨15, true, (407109/1000000)⟩, ⟨48, true, (367957/1000000)⟩, ⟨14, true, (249409/500000)⟩, ⟨13, true, (101919/250000)⟩, ⟨127, true, (245827/1000000)⟩, ⟨568, true, (29051/100000)⟩, ⟨157, true, (7381/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 38, [57, 108, 8], ⟨18, true, (99631/200000)⟩⟩, ⟨.polynomial 108, [109, 19, 85], ⟨689, false, (268639/500000)⟩⟩, ⟨.polynomial 115, [25, 86, 95], ⟨78, false, (74457/125000)⟩⟩, ⟨.polynomial 109, [83, 8, 101], ⟨247, false, (134417/250000)⟩⟩, ⟨.polynomial 45, [64, 32, 68], ⟨278, true, (407297/1000000)⟩⟩, ⟨.polynomial 100, [17, 20, 103], ⟨134, true, (36189/62500)⟩⟩, ⟨.polynomial 50, [104, 32, 102], ⟨148, true, (183983/500000)⟩⟩, ⟨.polynomial 51, [66, 32, 70], ⟨469, true, (408803/1000000)⟩⟩]
def state44 : List Endpoint := [⟨469, true, (408803/1000000)⟩, ⟨148, true, (183983/500000)⟩, ⟨134, true, (36189/62500)⟩, ⟨278, true, (407297/1000000)⟩, ⟨247, false, (134417/250000)⟩, ⟨78, false, (74457/125000)⟩, ⟨689, false, (268639/500000)⟩, ⟨18, true, (99631/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 52, [10, 100], ⟨248, true, (17889/100000)⟩⟩, ⟨.polynomial 55, [2, 79], ⟨489, true, (22371/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [101, 26, 121, 32, 120, 24, 62], ⟨567, true, (11127/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [101, 113, 68, 33, 52, 66, 107], ⟨678, true, (89119/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [102, 114, 69, 34, 35, 113, 107], ⟨679, true, (106363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [103, 115, 70, 35, 60, 48, 107], ⟨689, true, (386953/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [101, 21, 65, 124, 130, 52, 60], ⟨247, true, (387139/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [102, 22, 66, 125, 129, 120, 46], ⟨267, true, (13281/125000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (13281/125000)⟩, ⟨247, true, (387139/1000000)⟩, ⟨689, true, (386953/1000000)⟩, ⟨679, true, (106363/1000000)⟩, ⟨678, true, (89119/500000)⟩, ⟨567, true, (11127/100000)⟩, ⟨489, true, (22371/125000)⟩, ⟨248, true, (17889/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨267, true, (13281/125000)⟩, ⟨247, true, (387139/1000000)⟩, ⟨689, true, (386953/1000000)⟩, ⟨679, true, (106363/1000000)⟩, ⟨678, true, (89119/500000)⟩, ⟨567, true, (11127/100000)⟩, ⟨489, true, (22371/125000)⟩, ⟨248, true, (17889/100000)⟩, ⟨469, true, (408803/1000000)⟩, ⟨148, true, (183983/500000)⟩, ⟨134, true, (36189/62500)⟩, ⟨278, true, (407297/1000000)⟩, ⟨247, false, (134417/250000)⟩, ⟨78, false, (74457/125000)⟩, ⟨689, false, (268639/500000)⟩, ⟨18, true, (99631/200000)⟩, ⟨58, true, (578471/1000000)⟩, ⟨15, true, (407109/1000000)⟩, ⟨48, true, (367957/1000000)⟩, ⟨14, true, (249409/500000)⟩, ⟨13, true, (101919/250000)⟩, ⟨127, true, (245827/1000000)⟩, ⟨568, true, (29051/100000)⟩, ⟨157, true, (7381/62500)⟩, ⟨168, true, (208961/1000000)⟩, ⟨578, true, (192683/1000000)⟩, ⟨257, true, (151567/1000000)⟩, ⟨347, true, (291283/1000000)⟩, ⟨279, true, (22529/125000)⟩, ⟨369, true, (152659/1000000)⟩, ⟨69, true, (246217/1000000)⟩, ⟨356, true, (209273/1000000)⟩, ⟨269, true, (90101/500000)⟩, ⟨47, true, (41961/200000)⟩, ⟨36, true, (59241/500000)⟩, ⟨129, true, (55869/500000)⟩, ⟨479, true, (64893/500000)⟩, ⟨268, true, (64689/500000)⟩, ⟨149, true, (51823/500000)⟩, ⟨569, true, (347819/1000000)⟩, ⟨146, true, (408399/1000000)⟩, ⟨389, true, (208477/500000)⟩, ⟨245, true, (417509/1000000)⟩, ⟨237, true, (34839/100000)⟩, ⟨78, true, (406881/1000000)⟩, ⟨124, true, (377251/500000)⟩, ⟨89, true, (377041/500000)⟩, ⟨27, true, (137323/1000000)⟩, ⟨17, true, (196013/1000000)⟩, ⟨456, true, (231509/1000000)⟩, ⟨67, true, (8851/62500)⟩, ⟨278, false, (301547/500000)⟩, ⟨469, false, (301553/500000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 33, 34, 35, 36, 37, 38, 40, 41, 44, 45, 49, 50, 51, 54, 56, 57, 62, 63, 66, 67, 69, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [70, 23, 48, 93, 94, 49, 40], ⟨467, true, (178579/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 5, 92, 51, 101, 44, 91], ⟨236, true, (66437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [15, 6, 93, 52, 94, 80, 79], ⟨169, true, (137221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [70, 5, 33, 94, 70], ⟨69, false, (198271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [68, 53, 92, 93, 102, 23, 21], ⟨16, true, (9981/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [68, 86, 26, 6, 68], ⟨127, false, (99089/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [18, 5, 6, 95, 51, 27], ⟨126, true, (2994/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 15, 39, 96, 97, 94, 48], ⟨368, true, (31843/250000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (31843/250000)⟩, ⟨126, true, (2994/15625)⟩, ⟨127, false, (99089/250000)⟩, ⟨16, true, (9981/50000)⟩, ⟨69, false, (198271/500000)⟩, ⟨169, true, (137221/1000000)⟩, ⟨236, true, (66437/500000)⟩, ⟨467, true, (178579/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [70, 16, 40, 97, 71, 46], ⟨146, false, (118459/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 45, 37, 10, 99, 96, 50], ⟨378, true, (236087/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [70, 32, 47, 98, 57, 103, 54], ⟨67, true, (72287/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [68, 13, 43, 48, 53, 94, 93], ⟨456, true, (236263/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [69, 88, 40, 23, 54, 95, 94], ⟨457, true, (127431/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 49, 97, 40, 98, 53, 10], ⟨167, true, (144753/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [69, 90, 98, 4, 34, 29, 106], ⟨17, true, (19961/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 1, 14, 96, 114, 113, 112], ⟨27, true, (138457/1000000)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (138457/1000000)⟩, ⟨17, true, (19961/100000)⟩, ⟨167, true, (144753/1000000)⟩, ⟨457, true, (127431/1000000)⟩, ⟨456, true, (236263/1000000)⟩, ⟨67, true, (72287/500000)⟩, ⟨378, true, (236087/1000000)⟩, ⟨146, false, (118459/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 2, 15, 97, 98, 96, 55], ⟨579, true, (13301/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [71, 96, 42, 40, 48, 102, 9], ⟨367, true, (111449/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [32, 94, 21, 22, 48, 64], ⟨79, true, (191901/1000000)⟩⟩, ⟨.polynomial 56, [8, 22], ⟨89, true, (757787/1000000)⟩⟩, ⟨.polynomial 57, [20, 6], ⟨124, true, (757851/1000000)⟩⟩, ⟨.polynomial 58, [21, 24], ⟨249, true, (719461/1000000)⟩⟩, ⟨.polynomial 59, [22, 25], ⟨289, true, (719461/1000000)⟩⟩, ⟨.polynomial 60, [57, 12, 5], ⟨37, true, (74901/200000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (74901/200000)⟩, ⟨289, true, (719461/1000000)⟩, ⟨249, true, (719461/1000000)⟩, ⟨124, true, (757851/1000000)⟩, ⟨89, true, (757787/1000000)⟩, ⟨79, true, (191901/1000000)⟩, ⟨367, true, (111449/1000000)⟩, ⟨579, true, (13301/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 63, [57, 5, 60], ⟨49, true, (132873/250000)⟩⟩, ⟨.polynomial 102, [14, 116, 29], ⟨78, true, (103953/250000)⟩⟩, ⟨.polynomial 116, [93, 7, 102], ⟨78, false, (295797/500000)⟩⟩, ⟨.polynomial 66, [25, 27, 9], ⟨237, true, (350571/1000000)⟩⟩, ⟨.polynomial 67, [26, 60, 57], ⟨239, true, (93147/200000)⟩⟩, ⟨.polynomial 2, [118, 117, 17], ⟨245, true, (422263/1000000)⟩⟩, ⟨.polynomial 117, [93, 119, 23], ⟨146, false, (591879/1000000)⟩⟩, ⟨.polynomial 68, [57, 59, 14], ⟨259, true, (464809/1000000)⟩⟩]
def state49 : List Endpoint := [⟨259, true, (464809/1000000)⟩, ⟨146, false, (591879/1000000)⟩, ⟨245, true, (422263/1000000)⟩, ⟨239, true, (93147/200000)⟩, ⟨237, true, (350571/1000000)⟩, ⟨78, false, (295797/500000)⟩, ⟨78, true, (103953/250000)⟩, ⟨49, true, (132873/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 69, [25, 69, 56], ⟨128, true, (105991/200000)⟩⟩, ⟨.polynomial 70, [33, 70, 37], ⟨278, true, (51733/125000)⟩⟩, ⟨.polynomial 71, [24, 118, 110], ⟨389, true, (422087/1000000)⟩⟩, ⟨.polynomial 104, [116, 34, 21], ⟨146, true, (104083/250000)⟩⟩, ⟨.polynomial 73, [35, 72, 39], ⟨469, true, (51841/125000)⟩⟩, ⟨.polynomial 74, [60, 42, 23], ⟨156, true, (374119/1000000)⟩⟩, ⟨.polynomial 75, [43, 21, 41], ⟨569, true, (350643/1000000)⟩⟩, ⟨.polynomial 76, [138, 74, 137, 17, 102], ⟨29, true, (22381/200000)⟩⟩]
def state50 : List Endpoint := [⟨29, true, (22381/200000)⟩, ⟨569, true, (350643/1000000)⟩, ⟨156, true, (374119/1000000)⟩, ⟨469, true, (51841/125000)⟩, ⟨146, true, (104083/250000)⟩, ⟨389, true, (422087/1000000)⟩, ⟨278, true, (51733/125000)⟩, ⟨128, true, (105991/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨29, true, (22381/200000)⟩, ⟨569, true, (350643/1000000)⟩, ⟨156, true, (374119/1000000)⟩, ⟨469, true, (51841/125000)⟩, ⟨146, true, (104083/250000)⟩, ⟨389, true, (422087/1000000)⟩, ⟨278, true, (51733/125000)⟩, ⟨128, true, (105991/200000)⟩, ⟨259, true, (464809/1000000)⟩, ⟨146, false, (591879/1000000)⟩, ⟨245, true, (422263/1000000)⟩, ⟨239, true, (93147/200000)⟩, ⟨237, true, (350571/1000000)⟩, ⟨78, false, (295797/500000)⟩, ⟨78, true, (103953/250000)⟩, ⟨49, true, (132873/250000)⟩, ⟨37, true, (74901/200000)⟩, ⟨289, true, (719461/1000000)⟩, ⟨249, true, (719461/1000000)⟩, ⟨124, true, (757851/1000000)⟩, ⟨89, true, (757787/1000000)⟩, ⟨579, true, (13301/100000)⟩, ⟨27, true, (138457/1000000)⟩, ⟨17, true, (19961/100000)⟩, ⟨457, true, (127431/1000000)⟩, ⟨456, true, (236263/1000000)⟩, ⟨67, true, (72287/500000)⟩, ⟨378, true, (236087/1000000)⟩, ⟨368, true, (31843/250000)⟩, ⟨127, false, (99089/250000)⟩, ⟨16, true, (9981/50000)⟩, ⟨69, false, (198271/500000)⟩, ⟨169, true, (137221/1000000)⟩, ⟨236, true, (66437/500000)⟩, ⟨467, true, (178579/1000000)⟩, ⟨267, true, (13281/125000)⟩, ⟨247, true, (387139/1000000)⟩, ⟨689, true, (386953/1000000)⟩, ⟨679, true, (106363/1000000)⟩, ⟨678, true, (89119/500000)⟩, ⟨489, true, (22371/125000)⟩, ⟨248, true, (17889/100000)⟩, ⟨148, true, (183983/500000)⟩, ⟨134, true, (36189/62500)⟩, ⟨247, false, (134417/250000)⟩, ⟨689, false, (268639/500000)⟩, ⟨58, true, (578471/1000000)⟩, ⟨48, true, (367957/1000000)⟩, ⟨127, true, (245827/1000000)⟩, ⟨157, true, (7381/62500)⟩, ⟨279, true, (22529/125000)⟩, ⟨69, true, (246217/1000000)⟩, ⟨269, true, (90101/500000)⟩, ⟨129, true, (55869/500000)⟩, ⟨149, true, (51823/500000)⟩, ⟨278, false, (301547/500000)⟩, ⟨469, false, (301553/500000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 52, 54, 56, 58, 61, 63, 68, 70, 72, 75, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 111, [19, 35, 93, 48, 44], ⟨126, true, (96139/500000)⟩⟩, ⟨.polynomial 78, [11, 55, 20, 87, 67], ⟨145, true, (16293/125000)⟩⟩, ⟨.polynomial 105, [21, 86, 55, 0, 67], ⟨149, true, (52131/500000)⟩⟩, ⟨.polynomial 106, [104, 40, 98, 55, 34], ⟨268, true, (133013/1000000)⟩⟩, ⟨.polynomial 79, [102, 41, 99, 7, 35], ⟨468, true, (11751/62500)⟩⟩, ⟨.polynomial 80, [41, 88, 11, 90, 34], ⟨478, true, (37589/200000)⟩⟩, ⟨.polynomial 107, [42, 88, 56, 91, 35], ⟨479, true, (66563/500000)⟩⟩, ⟨.polynomial 8, [107, 12, 27, 101, 68], ⟨38, true, (26443/200000)⟩⟩]
def state51 : List Endpoint := [⟨38, true, (26443/200000)⟩, ⟨479, true, (66563/500000)⟩, ⟨478, true, (37589/200000)⟩, ⟨468, true, (11751/62500)⟩, ⟨268, true, (133013/1000000)⟩, ⟨149, true, (52131/500000)⟩, ⟨145, true, (16293/125000)⟩, ⟨126, true, (96139/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 81, [8, 89, 104, 25, 79], ⟨129, true, (55979/500000)⟩⟩, ⟨.polynomial 112, [60, 89, 29, 47, 54], ⟨79, true, (38527/200000)⟩⟩, ⟨.polynomial 83, [104, 61, 15, 111, 21, 105, 71], ⟨36, true, (60163/500000)⟩⟩, ⟨.polynomial 20, [21, 1, 97, 33, 29, 108, 74], ⟨47, true, (106993/500000)⟩⟩, ⟨.polynomial 85, [47, 32, 50, 112, 62, 107, 25], ⟨269, true, (183771/1000000)⟩⟩, ⟨.polynomial 86, [103, 108, 15, 5, 102, 59, 85], ⟨356, true, (53307/250000)⟩⟩, ⟨.polynomial 88, [109, 64, 51, 36, 34, 49, 69], ⟨69, true, (15633/62500)⟩⟩, ⟨.polynomial 26, [96, 4, 35, 104, 111, 43, 87], ⟨369, true, (153907/1000000)⟩⟩]
def state52 : List Endpoint := [⟨369, true, (153907/1000000)⟩, ⟨69, true, (15633/62500)⟩, ⟨356, true, (53307/250000)⟩, ⟨269, true, (183771/1000000)⟩, ⟨47, true, (106993/500000)⟩, ⟨36, true, (60163/500000)⟩, ⟨79, true, (38527/200000)⟩, ⟨129, true, (55979/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 89, [35, 44, 58, 49, 57, 105, 78], ⟨346, true, (97693/500000)⟩⟩, ⟨.polynomial 90, [24, 105, 98, 29, 8, 44, 78], ⟨137, true, (98989/500000)⟩⟩, ⟨.polynomial 28, [117, 103, 115, 61, 34, 16, 94], ⟨357, true, (212433/1000000)⟩⟩, ⟨.polynomial 91, [54, 16, 57, 38, 6, 104, 28], ⟨279, true, (9189/50000)⟩⟩, ⟨.polynomial 92, [114, 13, 25, 56, 31, 14, 81], ⟨347, true, (300423/1000000)⟩⟩, ⟨.polynomial 93, [124, 22, 36, 113, 21, 46, 87], ⟨56, true, (49543/250000)⟩⟩, ⟨.polynomial 30, [125, 71, 41, 119, 124, 46, 98], ⟨257, true, (19137/125000)⟩⟩, ⟨.polynomial 94, [70, 44, 63, 120, 43, 47, 98], ⟨578, true, (24437/125000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (24437/125000)⟩, ⟨257, true, (19137/125000)⟩, ⟨56, true, (49543/250000)⟩, ⟨347, true, (300423/1000000)⟩, ⟨279, true, (9189/50000)⟩, ⟨357, true, (212433/1000000)⟩, ⟨137, true, (98989/500000)⟩, ⟨346, true, (97693/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨578, true, (24437/125000)⟩, ⟨257, true, (19137/125000)⟩, ⟨56, true, (49543/250000)⟩, ⟨347, true, (300423/1000000)⟩, ⟨279, true, (9189/50000)⟩, ⟨357, true, (212433/1000000)⟩, ⟨137, true, (98989/500000)⟩, ⟨346, true, (97693/500000)⟩, ⟨369, true, (153907/1000000)⟩, ⟨69, true, (15633/62500)⟩, ⟨356, true, (53307/250000)⟩, ⟨269, true, (183771/1000000)⟩, ⟨47, true, (106993/500000)⟩, ⟨36, true, (60163/500000)⟩, ⟨79, true, (38527/200000)⟩, ⟨129, true, (55979/500000)⟩, ⟨479, true, (66563/500000)⟩, ⟨478, true, (37589/200000)⟩, ⟨468, true, (11751/62500)⟩, ⟨268, true, (133013/1000000)⟩, ⟨149, true, (52131/500000)⟩, ⟨126, true, (96139/500000)⟩, ⟨569, true, (350643/1000000)⟩, ⟨146, true, (104083/250000)⟩, ⟨389, true, (422087/1000000)⟩, ⟨259, true, (464809/1000000)⟩, ⟨245, true, (422263/1000000)⟩, ⟨237, true, (350571/1000000)⟩, ⟨78, true, (103953/250000)⟩, ⟨289, true, (719461/1000000)⟩, ⟨124, true, (757851/1000000)⟩, ⟨89, true, (757787/1000000)⟩, ⟨27, true, (138457/1000000)⟩, ⟨17, true, (19961/100000)⟩, ⟨457, true, (127431/1000000)⟩, ⟨456, true, (236263/1000000)⟩, ⟨67, true, (72287/500000)⟩, ⟨378, true, (236087/1000000)⟩, ⟨16, true, (9981/50000)⟩, ⟨169, true, (137221/1000000)⟩, ⟨467, true, (178579/1000000)⟩, ⟨267, true, (13281/125000)⟩, ⟨247, true, (387139/1000000)⟩, ⟨689, true, (386953/1000000)⟩, ⟨679, true, (106363/1000000)⟩, ⟨678, true, (89119/500000)⟩, ⟨127, true, (245827/1000000)⟩, ⟨469, false, (301553/500000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 28, 29, 32, 34, 36, 38, 41, 43, 44, 46, 47, 48, 49, 50, 51, 54, 56, 58, 59, 60, 61, 62, 63, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 31, [85, 39, 24, 21, 29, 80, 60], ⟨168, true, (53397/250000)⟩⟩, ⟨.polynomial 95, [27, 74, 78, 47, 26, 77, 58], ⟨157, true, (24041/200000)⟩⟩, ⟨.polynomial 96, [28, 45, 79, 21, 27, 20, 59], ⟨568, true, (150119/500000)⟩⟩, ⟨.polynomial 97, [33, 47, 79, 14, 45, 42, 50], ⟨127, true, (125037/500000)⟩⟩, ⟨.polynomial 113, [17, 42, 84], ⟨13, true, (206473/500000)⟩⟩, ⟨.polynomial 98, [17, 38, 81], ⟨14, true, (126649/250000)⟩⟩, ⟨.polynomial 35, [95, 92, 24], ⟨48, true, (5844/15625)⟩⟩, ⟨.polynomial 36, [95, 40, 5], ⟨15, true, (82563/200000)⟩⟩]
def state54 : List Endpoint := [⟨15, true, (82563/200000)⟩, ⟨48, true, (5844/15625)⟩, ⟨14, true, (126649/250000)⟩, ⟨13, true, (206473/500000)⟩, ⟨127, true, (125037/500000)⟩, ⟨568, true, (150119/500000)⟩, ⟨157, true, (24041/200000)⟩, ⟨168, true, (53397/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 114, [10, 94, 5], ⟨58, true, (59141/100000)⟩⟩, ⟨.polynomial 38, [47, 95, 8], ⟨18, true, (15819/31250)⟩⟩, ⟨.polynomial 108, [96, 19, 72], ⟨689, false, (533367/1000000)⟩⟩, ⟨.polynomial 115, [25, 73, 82], ⟨78, false, (29543/50000)⟩⟩, ⟨.polynomial 109, [70, 8, 88], ⟨247, false, (533421/1000000)⟩⟩, ⟨.polynomial 118, [97, 70, 24], ⟨469, false, (149931/250000)⟩⟩, ⟨.polynomial 45, [55, 33, 59], ⟨278, true, (417499/1000000)⟩⟩, ⟨.polynomial 46, [19, 67, 86], ⟨278, false, (119943/200000)⟩⟩]
def state55 : List Endpoint := [⟨278, false, (119943/200000)⟩, ⟨278, true, (417499/1000000)⟩, ⟨469, false, (149931/250000)⟩, ⟨247, false, (533421/1000000)⟩, ⟨78, false, (29543/50000)⟩, ⟨689, false, (533367/1000000)⟩, ⟨18, true, (15819/31250)⟩, ⟨58, true, (59141/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 100, [19, 22, 92], ⟨134, true, (591401/1000000)⟩⟩, ⟨.polynomial 50, [93, 34, 91], ⟨148, true, (74789/200000)⟩⟩, ⟨.polynomial 51, [58, 34, 62], ⟨469, true, (104517/250000)⟩⟩, ⟨.polynomial 52, [12, 89], ⟨248, true, (45459/250000)⟩⟩, ⟨.polynomial 55, [2, 68], ⟨489, true, (45469/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [90, 28, 110, 34, 109, 26, 55], ⟨567, true, (111917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 102, 60, 35, 50, 59, 96], ⟨678, true, (36353/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [91, 103, 61, 36, 37, 102, 96], ⟨679, true, (107039/1000000)⟩⟩]
def state56 : List Endpoint := [⟨679, true, (107039/1000000)⟩, ⟨678, true, (36353/200000)⟩, ⟨567, true, (111917/1000000)⟩, ⟨489, true, (45469/250000)⟩, ⟨248, true, (45459/250000)⟩, ⟨469, true, (104517/250000)⟩, ⟨148, true, (74789/200000)⟩, ⟨134, true, (591401/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [92, 104, 62, 37, 55, 48, 96], ⟨689, true, (24359/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [90, 23, 58, 113, 119, 51, 55], ⟨247, true, (97451/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [91, 24, 59, 114, 118, 109, 47], ⟨267, true, (106989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [92, 25, 60, 115, 116, 62, 50], ⟨467, true, (18189/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [16, 5, 114, 64, 123, 55, 113], ⟨236, true, (133541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [17, 6, 115, 65, 116, 102, 101], ⟨169, true, (138511/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [92, 5, 39, 116, 92], ⟨69, false, (393751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [90, 66, 114, 115, 124, 25, 23], ⟨16, true, (201617/1000000)⟩⟩]
def state57 : List Endpoint := [⟨16, true, (201617/1000000)⟩, ⟨69, false, (393751/1000000)⟩, ⟨169, true, (138511/1000000)⟩, ⟨236, true, (133541/1000000)⟩, ⟨467, true, (18189/100000)⟩, ⟨267, true, (106989/1000000)⟩, ⟨247, true, (97451/250000)⟩, ⟨689, true, (24359/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [90, 108, 28, 6, 90], ⟨127, false, (393691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [20, 5, 6, 117, 63, 29], ⟨126, true, (97801/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [91, 15, 45, 118, 119, 116, 58], ⟨368, true, (127917/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [92, 16, 46, 119, 93, 55], ⟨146, false, (588661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [93, 52, 40, 10, 121, 118, 60], ⟨378, true, (47871/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [92, 34, 56, 120, 69, 125, 65], ⟨67, true, (73269/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [90, 13, 49, 57, 64, 116, 115], ⟨456, true, (23941/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [91, 110, 43, 24, 65, 117, 116], ⟨457, true, (1999/15625)⟩⟩]
def state58 : List Endpoint := [⟨457, true, (1999/15625)⟩, ⟨456, true, (23941/100000)⟩, ⟨67, true, (73269/500000)⟩, ⟨378, true, (47871/200000)⟩, ⟨146, false, (588661/1000000)⟩, ⟨368, true, (127917/1000000)⟩, ⟨126, true, (97801/500000)⟩, ⟨127, false, (393691/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨457, true, (1999/15625)⟩, ⟨456, true, (23941/100000)⟩, ⟨67, true, (73269/500000)⟩, ⟨378, true, (47871/200000)⟩, ⟨146, false, (588661/1000000)⟩, ⟨368, true, (127917/1000000)⟩, ⟨126, true, (97801/500000)⟩, ⟨127, false, (393691/1000000)⟩, ⟨16, true, (201617/1000000)⟩, ⟨69, false, (393751/1000000)⟩, ⟨169, true, (138511/1000000)⟩, ⟨236, true, (133541/1000000)⟩, ⟨467, true, (18189/100000)⟩, ⟨267, true, (106989/1000000)⟩, ⟨247, true, (97451/250000)⟩, ⟨689, true, (24359/62500)⟩, ⟨679, true, (107039/1000000)⟩, ⟨678, true, (36353/200000)⟩, ⟨567, true, (111917/1000000)⟩, ⟨489, true, (45469/250000)⟩, ⟨248, true, (45459/250000)⟩, ⟨148, true, (74789/200000)⟩, ⟨134, true, (591401/1000000)⟩, ⟨278, false, (119943/200000)⟩, ⟨469, false, (149931/250000)⟩, ⟨247, false, (533421/1000000)⟩, ⟨689, false, (533367/1000000)⟩, ⟨18, true, (15819/31250)⟩, ⟨58, true, (59141/100000)⟩, ⟨48, true, (5844/15625)⟩, ⟨13, true, (206473/500000)⟩, ⟨127, true, (125037/500000)⟩, ⟨157, true, (24041/200000)⟩, ⟨168, true, (53397/250000)⟩, ⟨578, true, (24437/125000)⟩, ⟨257, true, (19137/125000)⟩, ⟨347, true, (300423/1000000)⟩, ⟨279, true, (9189/50000)⟩, ⟨369, true, (153907/1000000)⟩, ⟨69, true, (15633/62500)⟩, ⟨356, true, (53307/250000)⟩, ⟨269, true, (183771/1000000)⟩, ⟨47, true, (106993/500000)⟩, ⟨36, true, (60163/500000)⟩, ⟨129, true, (55979/500000)⟩, ⟨479, true, (66563/500000)⟩, ⟨268, true, (133013/1000000)⟩, ⟨149, true, (52131/500000)⟩, ⟨569, true, (350643/1000000)⟩, ⟨146, true, (104083/250000)⟩, ⟨89, true, (757787/1000000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 31, 33, 35, 36, 38, 39, 40, 41, 43, 44, 48, 49, 50, 51, 52, 53, 55, 56, 59, 60, 62, 63, 71, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 45, 82, 36, 83, 49, 10], ⟨167, true, (36657/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [54, 75, 83, 4, 31, 28, 91], ⟨17, true, (12599/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 1, 14, 81, 99, 98, 97], ⟨27, true, (13933/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 2, 15, 82, 83, 81, 51], ⟨579, true, (133703/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 81, 38, 36, 44, 87, 9], ⟨367, true, (112077/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [31, 79, 21, 22, 44, 55], ⟨79, true, (19569/100000)⟩⟩, ⟨.polynomial 56, [8, 22], ⟨89, true, (760427/1000000)⟩⟩, ⟨.polynomial 57, [20, 6], ⟨124, true, (760467/1000000)⟩⟩]
def state59 : List Endpoint := [⟨124, true, (760467/1000000)⟩, ⟨89, true, (760427/1000000)⟩, ⟨79, true, (19569/100000)⟩, ⟨367, true, (112077/1000000)⟩, ⟨579, true, (133703/1000000)⟩, ⟨27, true, (13933/100000)⟩, ⟨17, true, (12599/62500)⟩, ⟨167, true, (36657/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 58, [21, 24], ⟨249, true, (360439/500000)⟩⟩, ⟨.polynomial 59, [22, 25], ⟨289, true, (360439/500000)⟩⟩, ⟨.polynomial 60, [53, 12, 5], ⟨37, true, (378941/1000000)⟩⟩, ⟨.polynomial 63, [53, 5, 56], ⟨49, true, (271401/500000)⟩⟩, ⟨.polynomial 102, [14, 101, 29], ⟨78, true, (421303/1000000)⟩⟩, ⟨.polynomial 116, [78, 7, 87], ⟨78, false, (117561/200000)⟩⟩, ⟨.polynomial 66, [25, 27, 9], ⟨237, true, (352607/1000000)⟩⟩, ⟨.polynomial 67, [26, 56, 53], ⟨239, true, (471219/1000000)⟩⟩]
def state60 : List Endpoint := [⟨239, true, (471219/1000000)⟩, ⟨237, true, (352607/1000000)⟩, ⟨78, false, (117561/200000)⟩, ⟨78, true, (421303/1000000)⟩, ⟨49, true, (271401/500000)⟩, ⟨37, true, (378941/1000000)⟩, ⟨289, true, (360439/500000)⟩, ⟨249, true, (360439/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 2, [103, 102, 17], ⟨245, true, (42541/100000)⟩⟩, ⟨.polynomial 117, [78, 104, 23], ⟨146, false, (587893/1000000)⟩⟩, ⟨.polynomial 68, [53, 55, 14], ⟨259, true, (470579/1000000)⟩⟩, ⟨.polynomial 69, [25, 65, 52], ⟨128, true, (542203/1000000)⟩⟩, ⟨.polynomial 70, [33, 66, 37], ⟨278, true, (421767/1000000)⟩⟩, ⟨.polynomial 71, [24, 103, 95], ⟨389, true, (85071/200000)⟩⟩, ⟨.polynomial 104, [101, 34, 21], ⟨146, true, (210759/500000)⟩⟩, ⟨.polynomial 73, [35, 68, 39], ⟨469, true, (84411/200000)⟩⟩]
def state61 : List Endpoint := [⟨469, true, (84411/200000)⟩, ⟨146, true, (210759/500000)⟩, ⟨389, true, (85071/200000)⟩, ⟨278, true, (421767/1000000)⟩, ⟨128, true, (542203/1000000)⟩, ⟨259, true, (470579/1000000)⟩, ⟨146, false, (587893/1000000)⟩, ⟨245, true, (42541/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 74, [56, 42, 23], ⟨156, true, (303/800)⟩⟩, ⟨.polynomial 75, [43, 21, 41], ⟨569, true, (352659/1000000)⟩⟩, ⟨.polynomial 76, [123, 70, 122, 17, 87], ⟨29, true, (56063/500000)⟩⟩, ⟨.polynomial 111, [19, 40, 114, 58, 52], ⟨126, true, (196127/1000000)⟩⟩, ⟨.polynomial 78, [11, 75, 20, 108, 88], ⟨145, true, (32823/250000)⟩⟩, ⟨.polynomial 105, [21, 107, 73, 0, 88], ⟨149, true, (4189/40000)⟩⟩, ⟨.polynomial 106, [125, 45, 119, 71, 39], ⟨268, true, (67729/500000)⟩⟩, ⟨.polynomial 79, [123, 46, 120, 7, 40], ⟨468, true, (95869/500000)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (95869/500000)⟩, ⟨268, true, (67729/500000)⟩, ⟨149, true, (4189/40000)⟩, ⟨145, true, (32823/250000)⟩, ⟨126, true, (196127/1000000)⟩, ⟨29, true, (56063/500000)⟩, ⟨569, true, (352659/1000000)⟩, ⟨156, true, (303/800)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 80, [46, 109, 11, 111, 39], ⟨478, true, (95857/500000)⟩⟩, ⟨.polynomial 107, [47, 109, 70, 112, 40], ⟨479, true, (27099/200000)⟩⟩, ⟨.polynomial 8, [128, 12, 27, 122, 89], ⟨38, true, (4153/31250)⟩⟩, ⟨.polynomial 81, [8, 110, 125, 25, 100], ⟨129, true, (112179/1000000)⟩⟩, ⟨.polynomial 112, [75, 110, 29, 52, 62], ⟨79, true, (196219/1000000)⟩⟩, ⟨.polynomial 83, [125, 76, 15, 132, 21, 126, 92], ⟨36, true, (12167/100000)⟩⟩, ⟨.polynomial 20, [21, 1, 118, 35, 29, 129, 95], ⟨47, true, (108549/500000)⟩⟩, ⟨.polynomial 85, [52, 32, 55, 133, 76, 128, 25], ⟨269, true, (187077/1000000)⟩⟩]
def state63 : List Endpoint := [⟨269, true, (187077/1000000)⟩, ⟨47, true, (108549/500000)⟩, ⟨36, true, (12167/100000)⟩, ⟨79, true, (196219/1000000)⟩, ⟨129, true, (112179/1000000)⟩, ⟨38, true, (4153/31250)⟩, ⟨479, true, (27099/200000)⟩, ⟨478, true, (95857/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨269, true, (187077/1000000)⟩, ⟨47, true, (108549/500000)⟩, ⟨36, true, (12167/100000)⟩, ⟨79, true, (196219/1000000)⟩, ⟨129, true, (112179/1000000)⟩, ⟨38, true, (4153/31250)⟩, ⟨479, true, (27099/200000)⟩, ⟨478, true, (95857/500000)⟩, ⟨468, true, (95869/500000)⟩, ⟨268, true, (67729/500000)⟩, ⟨149, true, (4189/40000)⟩, ⟨145, true, (32823/250000)⟩, ⟨126, true, (196127/1000000)⟩, ⟨29, true, (56063/500000)⟩, ⟨569, true, (352659/1000000)⟩, ⟨156, true, (303/800)⟩, ⟨146, true, (210759/500000)⟩, ⟨389, true, (85071/200000)⟩, ⟨128, true, (542203/1000000)⟩, ⟨259, true, (470579/1000000)⟩, ⟨146, false, (587893/1000000)⟩, ⟨245, true, (42541/100000)⟩, ⟨239, true, (471219/1000000)⟩, ⟨237, true, (352607/1000000)⟩, ⟨78, true, (421303/1000000)⟩, ⟨49, true, (271401/500000)⟩, ⟨37, true, (378941/1000000)⟩, ⟨289, true, (360439/500000)⟩, ⟨124, true, (760467/1000000)⟩, ⟨89, true, (760427/1000000)⟩, ⟨579, true, (133703/1000000)⟩, ⟨27, true, (13933/100000)⟩, ⟨17, true, (12599/62500)⟩, ⟨457, true, (1999/15625)⟩, ⟨456, true, (23941/100000)⟩, ⟨67, true, (73269/500000)⟩, ⟨378, true, (47871/200000)⟩, ⟨368, true, (127917/1000000)⟩, ⟨16, true, (201617/1000000)⟩, ⟨169, true, (138511/1000000)⟩, ⟨236, true, (133541/1000000)⟩, ⟨467, true, (18189/100000)⟩, ⟨267, true, (106989/1000000)⟩, ⟨247, true, (97451/250000)⟩, ⟨689, true, (24359/62500)⟩, ⟨679, true, (107039/1000000)⟩, ⟨678, true, (36353/200000)⟩, ⟨489, true, (45469/250000)⟩, ⟨248, true, (45459/250000)⟩, ⟨148, true, (74789/200000)⟩, ⟨134, true, (591401/1000000)⟩, ⟨278, false, (119943/200000)⟩, ⟨469, false, (149931/250000)⟩, ⟨58, true, (59141/100000)⟩, ⟨48, true, (5844/15625)⟩, ⟨127, true, (125037/500000)⟩, ⟨157, true, (24041/200000)⟩, ⟨279, true, (9189/50000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 36, 37, 38, 40, 41, 42, 43, 45, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 68, 69, 71, 72, 77, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 86, [91, 96, 15, 5, 90, 53, 73], ⟨356, true, (215981/1000000)⟩⟩, ⟨.polynomial 88, [97, 58, 45, 32, 30, 43, 52], ⟨69, true, (254707/1000000)⟩⟩, ⟨.polynomial 26, [84, 4, 31, 92, 99, 39, 75], ⟨369, true, (154799/1000000)⟩⟩, ⟨.polynomial 89, [31, 40, 52, 43, 51, 93, 66], ⟨346, true, (197877/1000000)⟩⟩, ⟨.polynomial 90, [22, 93, 86, 27, 8, 40, 66], ⟨137, true, (200403/1000000)⟩⟩, ⟨.polynomial 28, [105, 91, 103, 55, 31, 16, 82], ⟨357, true, (215207/1000000)⟩⟩, ⟨.polynomial 91, [48, 16, 51, 34, 6, 92, 26], ⟨279, true, (23389/125000)⟩⟩, ⟨.polynomial 92, [102, 13, 24, 50, 29, 14, 69], ⟨347, true, (153307/500000)⟩⟩]
def state64 : List Endpoint := [⟨347, true, (153307/500000)⟩, ⟨279, true, (23389/125000)⟩, ⟨357, true, (215207/1000000)⟩, ⟨137, true, (200403/1000000)⟩, ⟨346, true, (197877/1000000)⟩, ⟨369, true, (154799/1000000)⟩, ⟨69, true, (254707/1000000)⟩, ⟨356, true, (215981/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 93, [112, 22, 33, 101, 21, 42, 75], ⟨56, true, (50119/250000)⟩⟩, ⟨.polynomial 30, [113, 65, 37, 107, 112, 42, 86], ⟨257, true, (154263/1000000)⟩⟩, ⟨.polynomial 94, [64, 40, 57, 108, 39, 43, 86], ⟨578, true, (7919/40000)⟩⟩, ⟨.polynomial 31, [106, 50, 28, 23, 38, 101, 81], ⟨168, true, (216931/1000000)⟩⟩, ⟨.polynomial 95, [33, 95, 99, 67, 31, 98, 79], ⟨157, true, (60801/500000)⟩⟩, ⟨.polynomial 96, [34, 57, 100, 22, 32, 21, 80], ⟨568, true, (153239/500000)⟩⟩, ⟨.polynomial 97, [42, 59, 100, 14, 57, 53, 66], ⟨127, true, (254767/1000000)⟩⟩, ⟨.polynomial 113, [17, 53, 105], ⟨13, true, (416287/1000000)⟩⟩]
def state65 : List Endpoint := [⟨13, true, (416287/1000000)⟩, ⟨127, true, (254767/1000000)⟩, ⟨568, true, (153239/500000)⟩, ⟨157, true, (60801/500000)⟩, ⟨168, true, (216931/1000000)⟩, ⟨578, true, (7919/40000)⟩, ⟨257, true, (154263/1000000)⟩, ⟨56, true, (50119/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 98, [17, 48, 102], ⟨14, true, (255841/500000)⟩⟩, ⟨.polynomial 35, [116, 113, 25], ⟨48, true, (188869/500000)⟩⟩, ⟨.polynomial 36, [116, 50, 5], ⟨15, true, (208093/500000)⟩⟩, ⟨.polynomial 114, [10, 115, 5], ⟨58, true, (299977/500000)⟩⟩, ⟨.polynomial 38, [58, 116, 8], ⟨18, true, (127887/250000)⟩⟩, ⟨.polynomial 108, [117, 19, 93], ⟨689, false, (132197/250000)⟩⟩, ⟨.polynomial 115, [25, 94, 103], ⟨78, false, (146819/250000)⟩⟩, ⟨.polynomial 109, [91, 8, 109], ⟨247, false, (66091/125000)⟩⟩]
def state66 : List Endpoint := [⟨247, false, (66091/125000)⟩, ⟨78, false, (146819/250000)⟩, ⟨689, false, (132197/250000)⟩, ⟨18, true, (127887/250000)⟩, ⟨58, true, (299977/500000)⟩, ⟨15, true, (208093/500000)⟩, ⟨48, true, (188869/500000)⟩, ⟨14, true, (255841/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 118, [118, 91, 24], ⟨469, false, (298209/500000)⟩⟩, ⟨.polynomial 45, [67, 34, 71], ⟨278, true, (106053/250000)⟩⟩, ⟨.polynomial 46, [19, 88, 107], ⟨278, false, (596383/1000000)⟩⟩, ⟨.polynomial 100, [19, 22, 113], ⟨134, true, (600017/1000000)⟩⟩, ⟨.polynomial 50, [114, 35, 112], ⟨148, true, (188857/500000)⟩⟩, ⟨.polynomial 51, [70, 35, 74], ⟨469, true, (53053/125000)⟩⟩, ⟨.polynomial 52, [12, 110], ⟨248, true, (36729/200000)⟩⟩, ⟨.polynomial 55, [2, 89], ⟨489, true, (183709/1000000)⟩⟩]
def state67 : List Endpoint := [⟨489, true, (183709/1000000)⟩, ⟨248, true, (36729/200000)⟩, ⟨469, true, (53053/125000)⟩, ⟨148, true, (188857/500000)⟩, ⟨134, true, (600017/1000000)⟩, ⟨278, false, (596383/1000000)⟩, ⟨278, true, (106053/250000)⟩, ⟨469, false, (298209/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨489, true, (183709/1000000)⟩, ⟨248, true, (36729/200000)⟩, ⟨469, true, (53053/125000)⟩, ⟨148, true, (188857/500000)⟩, ⟨134, true, (600017/1000000)⟩, ⟨278, false, (596383/1000000)⟩, ⟨278, true, (106053/250000)⟩, ⟨469, false, (298209/500000)⟩, ⟨247, false, (66091/125000)⟩, ⟨78, false, (146819/250000)⟩, ⟨689, false, (132197/250000)⟩, ⟨18, true, (127887/250000)⟩, ⟨58, true, (299977/500000)⟩, ⟨15, true, (208093/500000)⟩, ⟨48, true, (188869/500000)⟩, ⟨14, true, (255841/500000)⟩, ⟨13, true, (416287/1000000)⟩, ⟨127, true, (254767/1000000)⟩, ⟨568, true, (153239/500000)⟩, ⟨157, true, (60801/500000)⟩, ⟨168, true, (216931/1000000)⟩, ⟨578, true, (7919/40000)⟩, ⟨257, true, (154263/1000000)⟩, ⟨347, true, (153307/500000)⟩, ⟨279, true, (23389/125000)⟩, ⟨357, true, (215207/1000000)⟩, ⟨346, true, (197877/1000000)⟩, ⟨369, true, (154799/1000000)⟩, ⟨69, true, (254707/1000000)⟩, ⟨356, true, (215981/1000000)⟩, ⟨269, true, (187077/1000000)⟩, ⟨47, true, (108549/500000)⟩, ⟨36, true, (12167/100000)⟩, ⟨79, true, (196219/1000000)⟩, ⟨129, true, (112179/1000000)⟩, ⟨479, true, (27099/200000)⟩, ⟨268, true, (67729/500000)⟩, ⟨149, true, (4189/40000)⟩, ⟨126, true, (196127/1000000)⟩, ⟨569, true, (352659/1000000)⟩, ⟨146, true, (210759/500000)⟩, ⟨389, true, (85071/200000)⟩, ⟨245, true, (42541/100000)⟩, ⟨237, true, (352607/1000000)⟩, ⟨78, true, (421303/1000000)⟩, ⟨124, true, (760467/1000000)⟩, ⟨89, true, (760427/1000000)⟩, ⟨27, true, (13933/100000)⟩, ⟨17, true, (12599/62500)⟩, ⟨457, true, (1999/15625)⟩, ⟨456, true, (23941/100000)⟩, ⟨67, true, (73269/500000)⟩, ⟨378, true, (47871/200000)⟩, ⟨16, true, (201617/1000000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 41, 42, 44, 46, 48, 49, 53, 55, 56, 60, 61, 63, 64, 65, 66, 67, 68, 70, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 26, 95, 32, 94, 25, 49], ⟨567, true, (112371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 87, 54, 33, 45, 53, 81], ⟨678, true, (18397/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 88, 55, 34, 35, 87, 81], ⟨679, true, (13443/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 89, 56, 35, 49, 44, 81], ⟨689, true, (391547/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 23, 52, 98, 104, 46, 49], ⟨247, true, (195781/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 24, 53, 99, 103, 94, 43], ⟨267, true, (107531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 25, 54, 100, 101, 56, 46], ⟨467, true, (18401/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [16, 5, 99, 58, 108, 50, 98], ⟨236, true, (13411/100000)⟩⟩]
def state68 : List Endpoint := [⟨236, true, (13411/100000)⟩, ⟨467, true, (18401/100000)⟩, ⟨267, true, (107531/1000000)⟩, ⟨247, true, (195781/500000)⟩, ⟨689, true, (391547/1000000)⟩, ⟨679, true, (13443/125000)⟩, ⟨678, true, (18397/100000)⟩, ⟨567, true, (112371/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [17, 6, 100, 59, 101, 87, 86], ⟨169, true, (139411/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [77, 5, 37, 101, 77], ⟨69, false, (97987/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 60, 99, 100, 109, 25, 23], ⟨16, true, (202869/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [75, 93, 28, 6, 75], ⟨127, false, (391933/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [76, 94, 29, 7, 76], ⟨147, false, (115083/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [21, 6, 7, 103, 58, 30], ⟨126, true, (199473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [22, 7, 8, 104, 78, 1], ⟨146, false, (584551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 17, 45, 105, 106, 103, 56], ⟨368, true, (16033/125000)⟩⟩]
def state69 : List Endpoint := [⟨368, true, (16033/125000)⟩, ⟨146, false, (584551/1000000)⟩, ⟨126, true, (199473/1000000)⟩, ⟨147, false, (115083/500000)⟩, ⟨127, false, (391933/1000000)⟩, ⟨16, true, (202869/1000000)⟩, ⟨69, false, (97987/250000)⟩, ⟨169, true, (139411/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 51, 40, 11, 107, 104, 57], ⟨378, true, (9659/40000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [78, 35, 53, 106, 64, 111, 61], ⟨67, true, (462/3125)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [76, 14, 48, 54, 60, 102, 101], ⟨456, true, (120747/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [77, 96, 43, 25, 61, 103, 102], ⟨457, true, (12827/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [77, 55, 105, 43, 106, 60, 11], ⟨167, true, (147903/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [77, 98, 106, 4, 37, 32, 114], ⟨17, true, (202869/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 1, 15, 104, 122, 121, 120], ⟨27, true, (140061/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 2, 16, 105, 106, 104, 62], ⟨579, true, (13431/100000)⟩⟩]
def state70 : List Endpoint := [⟨579, true, (13431/100000)⟩, ⟨27, true, (140061/1000000)⟩, ⟨17, true, (202869/1000000)⟩, ⟨167, true, (147903/1000000)⟩, ⟨457, true, (12827/100000)⟩, ⟨456, true, (120747/500000)⟩, ⟨67, true, (462/3125)⟩, ⟨378, true, (9659/40000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [79, 104, 45, 43, 53, 110, 8], ⟨367, true, (112507/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [35, 102, 22, 23, 53, 71], ⟨79, true, (3989/20000)⟩⟩, ⟨.polynomial 56, [8, 23], ⟨89, true, (381117/500000)⟩⟩, ⟨.polynomial 57, [21, 6], ⟨124, true, (190571/250000)⟩⟩, ⟨.polynomial 58, [22, 25], ⟨249, true, (28877/40000)⟩⟩, ⟨.polynomial 59, [23, 26], ⟨289, true, (28877/40000)⟩⟩, ⟨.polynomial 60, [62, 12, 5], ⟨37, true, (382017/1000000)⟩⟩, ⟨.polynomial 63, [62, 5, 66], ⟨49, true, (552043/1000000)⟩⟩]
def state71 : List Endpoint := [⟨49, true, (552043/1000000)⟩, ⟨37, true, (382017/1000000)⟩, ⟨289, true, (28877/40000)⟩, ⟨249, true, (28877/40000)⟩, ⟨124, true, (190571/250000)⟩, ⟨89, true, (381117/500000)⟩, ⟨79, true, (3989/20000)⟩, ⟨367, true, (112507/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨49, true, (552043/1000000)⟩, ⟨37, true, (382017/1000000)⟩, ⟨289, true, (28877/40000)⟩, ⟨249, true, (28877/40000)⟩, ⟨124, true, (190571/250000)⟩, ⟨89, true, (381117/500000)⟩, ⟨79, true, (3989/20000)⟩, ⟨367, true, (112507/1000000)⟩, ⟨579, true, (13431/100000)⟩, ⟨27, true, (140061/1000000)⟩, ⟨17, true, (202869/1000000)⟩, ⟨167, true, (147903/1000000)⟩, ⟨457, true, (12827/100000)⟩, ⟨456, true, (120747/500000)⟩, ⟨67, true, (462/3125)⟩, ⟨378, true, (9659/40000)⟩, ⟨368, true, (16033/125000)⟩, ⟨126, true, (199473/1000000)⟩, ⟨127, false, (391933/1000000)⟩, ⟨16, true, (202869/1000000)⟩, ⟨69, false, (97987/250000)⟩, ⟨169, true, (139411/1000000)⟩, ⟨236, true, (13411/100000)⟩, ⟨467, true, (18401/100000)⟩, ⟨267, true, (107531/1000000)⟩, ⟨247, true, (195781/500000)⟩, ⟨689, true, (391547/1000000)⟩, ⟨679, true, (13443/125000)⟩, ⟨678, true, (18397/100000)⟩, ⟨567, true, (112371/1000000)⟩, ⟨489, true, (183709/1000000)⟩, ⟨248, true, (36729/200000)⟩, ⟨148, true, (188857/500000)⟩, ⟨134, true, (600017/1000000)⟩, ⟨278, false, (596383/1000000)⟩, ⟨469, false, (298209/500000)⟩, ⟨247, false, (66091/125000)⟩, ⟨689, false, (132197/250000)⟩, ⟨58, true, (299977/500000)⟩, ⟨48, true, (188869/500000)⟩, ⟨127, true, (254767/1000000)⟩, ⟨157, true, (60801/500000)⟩, ⟨168, true, (216931/1000000)⟩, ⟨257, true, (154263/1000000)⟩, ⟨279, true, (23389/125000)⟩, ⟨369, true, (154799/1000000)⟩, ⟨69, true, (254707/1000000)⟩, ⟨269, true, (187077/1000000)⟩, ⟨129, true, (112179/1000000)⟩, ⟨479, true, (27099/200000)⟩, ⟨268, true, (67729/500000)⟩, ⟨149, true, (4189/40000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 42, 44, 46, 49, 51, 52, 54, 56, 59, 60, 62, 66, 67, 68, 69, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 102, [14, 90, 28], ⟨78, true, (42481/100000)⟩⟩, ⟨.polynomial 116, [67, 7, 76], ⟨78, false, (116809/200000)⟩⟩, ⟨.polynomial 66, [24, 26, 9], ⟨237, true, (88537/250000)⟩⟩, ⟨.polynomial 67, [25, 50, 48], ⟨239, true, (237993/500000)⟩⟩, ⟨.polynomial 2, [92, 91, 17], ⟨245, true, (213747/500000)⟩⟩, ⟨.polynomial 117, [67, 93, 22], ⟨146, false, (292011/500000)⟩⟩, ⟨.polynomial 68, [49, 50, 14], ⟨259, true, (95137/200000)⟩⟩, ⟨.polynomial 69, [24, 57, 49], ⟨128, true, (275931/500000)⟩⟩]
def state72 : List Endpoint := [⟨128, true, (275931/500000)⟩, ⟨259, true, (95137/200000)⟩, ⟨146, false, (292011/500000)⟩, ⟨245, true, (213747/500000)⟩, ⟨239, true, (237993/500000)⟩, ⟨237, true, (88537/250000)⟩, ⟨78, false, (116809/200000)⟩, ⟨78, true, (42481/100000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 70, [32, 58, 36], ⟨278, true, (426959/1000000)⟩⟩, ⟨.polynomial 71, [24, 92, 84], ⟨389, true, (17099/40000)⟩⟩, ⟨.polynomial 104, [90, 33, 21], ⟨146, true, (424913/1000000)⟩⟩, ⟨.polynomial 73, [34, 60, 38], ⟨469, true, (427049/1000000)⟩⟩, ⟨.polynomial 74, [53, 41, 23], ⟨156, true, (95469/250000)⟩⟩, ⟨.polynomial 75, [42, 21, 40], ⟨569, true, (14169/40000)⟩⟩, ⟨.polynomial 76, [112, 62, 111, 17, 76], ⟨29, true, (112307/1000000)⟩⟩, ⟨.polynomial 111, [19, 39, 103, 55, 51], ⟨126, true, (99921/500000)⟩⟩]
def state73 : List Endpoint := [⟨126, true, (99921/500000)⟩, ⟨29, true, (112307/1000000)⟩, ⟨569, true, (14169/40000)⟩, ⟨156, true, (95469/250000)⟩, ⟨469, true, (427049/1000000)⟩, ⟨146, true, (424913/1000000)⟩, ⟨389, true, (17099/40000)⟩, ⟨278, true, (426959/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 78, [11, 67, 20, 97, 77], ⟨145, true, (131959/1000000)⟩⟩, ⟨.polynomial 105, [21, 96, 65, 0, 77], ⟨149, true, (5253/50000)⟩⟩, ⟨.polynomial 106, [114, 44, 108, 65, 38], ⟨268, true, (137293/1000000)⟩⟩, ⟨.polynomial 79, [112, 45, 109, 7, 39], ⟨468, true, (194233/1000000)⟩⟩, ⟨.polynomial 80, [45, 98, 11, 100, 38], ⟨478, true, (194223/1000000)⟩⟩, ⟨.polynomial 107, [46, 98, 65, 101, 39], ⟨479, true, (13731/100000)⟩⟩, ⟨.polynomial 8, [117, 12, 27, 111, 78], ⟨38, true, (33337/250000)⟩⟩, ⟨.polynomial 81, [8, 99, 114, 25, 89], ⟨129, true, (28087/250000)⟩⟩]
def state74 : List Endpoint := [⟨129, true, (28087/250000)⟩, ⟨38, true, (33337/250000)⟩, ⟨479, true, (13731/100000)⟩, ⟨478, true, (194223/1000000)⟩, ⟨468, true, (194233/1000000)⟩, ⟨268, true, (137293/1000000)⟩, ⟨149, true, (5253/50000)⟩, ⟨145, true, (131959/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 112, [70, 99, 29, 51, 61], ⟨79, true, (99909/500000)⟩⟩, ⟨.polynomial 83, [114, 71, 15, 121, 21, 115, 81], ⟨36, true, (61443/500000)⟩⟩, ⟨.polynomial 20, [21, 1, 107, 35, 29, 118, 84], ⟨47, true, (3436/15625)⟩⟩, ⟨.polynomial 85, [51, 32, 54, 122, 71, 117, 25], ⟨269, true, (189943/1000000)⟩⟩, ⟨.polynomial 86, [113, 118, 15, 5, 112, 66, 95], ⟨356, true, (108909/500000)⟩⟩, ⟨.polynomial 88, [119, 73, 55, 38, 34, 53, 63], ⟨69, true, (32321/125000)⟩⟩, ⟨.polynomial 26, [106, 4, 35, 114, 121, 46, 97], ⟨369, true, (31103/200000)⟩⟩, ⟨.polynomial 89, [35, 47, 63, 53, 62, 115, 88], ⟨346, true, (39909/200000)⟩⟩]
def state75 : List Endpoint := [⟨346, true, (39909/200000)⟩, ⟨369, true, (31103/200000)⟩, ⟨69, true, (32321/125000)⟩, ⟨356, true, (108909/500000)⟩, ⟨269, true, (189943/1000000)⟩, ⟨47, true, (3436/15625)⟩, ⟨36, true, (61443/500000)⟩, ⟨79, true, (99909/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 90, [24, 115, 108, 29, 8, 47, 88], ⟨137, true, (202237/1000000)⟩⟩, ⟨.polynomial 28, [127, 113, 125, 66, 34, 16, 104], ⟨357, true, (108573/500000)⟩⟩, ⟨.polynomial 91, [58, 16, 61, 38, 6, 114, 28], ⟨279, true, (4749/25000)⟩⟩, ⟨.polynomial 92, [124, 13, 25, 60, 31, 14, 91], ⟨347, true, (77753/250000)⟩⟩, ⟨.polynomial 93, [134, 22, 36, 123, 21, 49, 97], ⟨56, true, (6321/31250)⟩⟩, ⟨.polynomial 30, [135, 78, 41, 129, 134, 49, 108], ⟨257, true, (77523/500000)⟩⟩, ⟨.polynomial 94, [77, 46, 68, 130, 43, 50, 108], ⟨578, true, (199643/1000000)⟩⟩, ⟨.polynomial 31, [128, 60, 29, 23, 41, 123, 103], ⟨168, true, (219833/1000000)⟩⟩]
def state76 : List Endpoint := [⟨168, true, (219833/1000000)⟩, ⟨578, true, (199643/1000000)⟩, ⟨257, true, (77523/500000)⟩, ⟨56, true, (6321/31250)⟩, ⟨347, true, (77753/250000)⟩, ⟨279, true, (4749/25000)⟩, ⟨357, true, (108573/500000)⟩, ⟨137, true, (202237/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨168, true, (219833/1000000)⟩, ⟨578, true, (199643/1000000)⟩, ⟨257, true, (77523/500000)⟩, ⟨56, true, (6321/31250)⟩, ⟨347, true, (77753/250000)⟩, ⟨279, true, (4749/25000)⟩, ⟨357, true, (108573/500000)⟩, ⟨137, true, (202237/1000000)⟩, ⟨346, true, (39909/200000)⟩, ⟨369, true, (31103/200000)⟩, ⟨69, true, (32321/125000)⟩, ⟨356, true, (108909/500000)⟩, ⟨269, true, (189943/1000000)⟩, ⟨47, true, (3436/15625)⟩, ⟨36, true, (61443/500000)⟩, ⟨79, true, (99909/500000)⟩, ⟨129, true, (28087/250000)⟩, ⟨479, true, (13731/100000)⟩, ⟨478, true, (194223/1000000)⟩, ⟨468, true, (194233/1000000)⟩, ⟨268, true, (137293/1000000)⟩, ⟨149, true, (5253/50000)⟩, ⟨126, true, (99921/500000)⟩, ⟨569, true, (14169/40000)⟩, ⟨146, true, (424913/1000000)⟩, ⟨389, true, (17099/40000)⟩, ⟨259, true, (95137/200000)⟩, ⟨245, true, (213747/500000)⟩, ⟨237, true, (88537/250000)⟩, ⟨78, true, (42481/100000)⟩, ⟨124, true, (190571/250000)⟩, ⟨89, true, (381117/500000)⟩, ⟨27, true, (140061/1000000)⟩, ⟨17, true, (202869/1000000)⟩, ⟨457, true, (12827/100000)⟩, ⟨456, true, (120747/500000)⟩, ⟨67, true, (462/3125)⟩, ⟨378, true, (9659/40000)⟩, ⟨16, true, (202869/1000000)⟩, ⟨169, true, (139411/1000000)⟩, ⟨467, true, (18401/100000)⟩, ⟨267, true, (107531/1000000)⟩, ⟨247, true, (195781/500000)⟩, ⟨689, true, (391547/1000000)⟩, ⟨679, true, (13443/125000)⟩, ⟨678, true, (18397/100000)⟩, ⟨469, false, (298209/500000)⟩, ⟨127, true, (254767/1000000)⟩, ⟨189, false, (6594284530637/12550000000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨24, false, (2638742334071/5020000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 29, 30, 33, 35, 37, 39, 44, 45, 49, 50, 52, 53, 54, 55, 59, 61, 63, 64, 65, 66, 67, 68, 75, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 95, [27, 73, 77, 47, 26, 76, 57], ⟨157, true, (122863/1000000)⟩⟩, ⟨.polynomial 96, [28, 44, 78, 21, 27, 20, 58], ⟨568, true, (6219/20000)⟩⟩, ⟨.polynomial 97, [32, 46, 78, 14, 44, 41, 48], ⟨127, true, (64649/250000)⟩⟩, ⟨.polynomial 113, [17, 41, 83], ⟨13, true, (83751/200000)⟩⟩, ⟨.polynomial 98, [17, 37, 80], ⟨14, true, (515773/1000000)⟩⟩, ⟨.polynomial 35, [94, 91, 24], ⟨48, true, (380233/1000000)⟩⟩, ⟨.polynomial 36, [94, 39, 5], ⟨15, true, (104683/250000)⟩⟩, ⟨.polynomial 114, [10, 93, 5], ⟨58, true, (303111/500000)⟩⟩]
def state77 : List Endpoint := [⟨58, true, (303111/500000)⟩, ⟨15, true, (104683/250000)⟩, ⟨48, true, (380233/1000000)⟩, ⟨14, true, (515773/1000000)⟩, ⟨13, true, (83751/200000)⟩, ⟨127, true, (64649/250000)⟩, ⟨568, true, (6219/20000)⟩, ⟨157, true, (122863/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 38, [46, 94, 8], ⟨18, true, (257851/500000)⟩⟩, ⟨.polynomial 108, [95, 19, 71], ⟨689, false, (524927/1000000)⟩⟩, ⟨.polynomial 115, [25, 72, 81], ⟨78, false, (583677/1000000)⟩⟩, ⟨.polynomial 109, [69, 8, 87], ⟨247, false, (524899/1000000)⟩⟩, ⟨.polynomial 119, [54, 69, 17], ⟨479, false, (294973/1000000)⟩⟩, ⟨.polynomial 45, [54, 33, 58], ⟨278, true, (214397/500000)⟩⟩, ⟨.polynomial 100, [18, 21, 90], ⟨134, true, (606249/1000000)⟩⟩, ⟨.polynomial 50, [91, 33, 89], ⟨148, true, (380223/1000000)⟩⟩]
def state78 : List Endpoint := [⟨148, true, (380223/1000000)⟩, ⟨134, true, (606249/1000000)⟩, ⟨278, true, (214397/500000)⟩, ⟨479, false, (294973/1000000)⟩, ⟨247, false, (524899/1000000)⟩, ⟨78, false, (583677/1000000)⟩, ⟨689, false, (524927/1000000)⟩, ⟨18, true, (257851/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 51, [56, 33, 60], ⟨469, true, (6701/15625)⟩⟩, ⟨.polynomial 52, [11, 87], ⟨248, true, (92429/500000)⟩⟩, ⟨.polynomial 55, [2, 66], ⟨489, true, (184929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [88, 27, 108, 33, 107, 25, 53], ⟨567, true, (56349/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 100, 58, 34, 49, 57, 94], ⟨678, true, (92697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [89, 101, 59, 35, 36, 100, 94], ⟨679, true, (108051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [90, 102, 60, 36, 53, 47, 94], ⟨689, true, (392731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [88, 22, 56, 111, 117, 50, 53], ⟨247, true, (49093/125000)⟩⟩]
def state79 : List Endpoint := [⟨247, true, (49093/125000)⟩, ⟨689, true, (392731/1000000)⟩, ⟨679, true, (108051/1000000)⟩, ⟨678, true, (92697/500000)⟩, ⟨567, true, (56349/500000)⟩, ⟨489, true, (184929/1000000)⟩, ⟨248, true, (92429/500000)⟩, ⟨469, true, (6701/15625)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [89, 23, 57, 112, 116, 107, 46], ⟨267, true, (21611/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [90, 24, 58, 113, 114, 60, 49], ⟨467, true, (92707/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [15, 5, 112, 62, 121, 54, 111], ⟨236, true, (134609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [16, 6, 113, 63, 114, 100, 99], ⟨169, true, (8757/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [90, 5, 38, 114, 90], ⟨68, false, (56299/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [91, 6, 39, 115, 91], ⟨69, false, (97691/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [89, 65, 113, 114, 123, 25, 23], ⟨16, true, (50963/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [89, 107, 28, 7, 89], ⟨127, false, (390751/1000000)⟩⟩]
def state80 : List Endpoint := [⟨127, false, (390751/1000000)⟩, ⟨16, true, (50963/250000)⟩, ⟨69, false, (97691/250000)⟩, ⟨68, false, (56299/250000)⟩, ⟨169, true, (8757/62500)⟩, ⟨236, true, (134609/1000000)⟩, ⟨467, true, (92707/500000)⟩, ⟨267, true, (21611/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨127, false, (390751/1000000)⟩, ⟨16, true, (50963/250000)⟩, ⟨69, false, (97691/250000)⟩, ⟨68, false, (56299/250000)⟩, ⟨169, true, (8757/62500)⟩, ⟨236, true, (134609/1000000)⟩, ⟨467, true, (92707/500000)⟩, ⟨267, true, (21611/200000)⟩, ⟨247, true, (49093/125000)⟩, ⟨689, true, (392731/1000000)⟩, ⟨679, true, (108051/1000000)⟩, ⟨678, true, (92697/500000)⟩, ⟨567, true, (56349/500000)⟩, ⟨489, true, (184929/1000000)⟩, ⟨248, true, (92429/500000)⟩, ⟨469, true, (6701/15625)⟩, ⟨148, true, (380223/1000000)⟩, ⟨134, true, (606249/1000000)⟩, ⟨278, true, (214397/500000)⟩, ⟨479, false, (294973/1000000)⟩, ⟨247, false, (524899/1000000)⟩, ⟨689, false, (524927/1000000)⟩, ⟨18, true, (257851/500000)⟩, ⟨58, true, (303111/500000)⟩, ⟨48, true, (380233/1000000)⟩, ⟨13, true, (83751/200000)⟩, ⟨127, true, (64649/250000)⟩, ⟨568, true, (6219/20000)⟩, ⟨157, true, (122863/1000000)⟩, ⟨578, true, (199643/1000000)⟩, ⟨257, true, (77523/500000)⟩, ⟨347, true, (77753/250000)⟩, ⟨279, true, (4749/25000)⟩, ⟨369, true, (31103/200000)⟩, ⟨69, true, (32321/125000)⟩, ⟨356, true, (108909/500000)⟩, ⟨269, true, (189943/1000000)⟩, ⟨36, true, (61443/500000)⟩, ⟨129, true, (28087/250000)⟩, ⟨479, true, (13731/100000)⟩, ⟨268, true, (137293/1000000)⟩, ⟨149, true, (5253/50000)⟩, ⟨569, true, (14169/40000)⟩, ⟨146, true, (424913/1000000)⟩, ⟨389, true, (17099/40000)⟩, ⟨245, true, (213747/500000)⟩, ⟨78, true, (42481/100000)⟩, ⟨27, true, (140061/1000000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 29, 30, 31, 33, 34, 36, 37, 41, 42, 43, 44, 46, 48, 49, 52, 53, 55, 56, 57, 59, 61, 64, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [57, 74, 26, 8, 57], ⟨147, false, (45031/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [21, 7, 8, 83, 58, 0], ⟨146, false, (290329/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [22, 8, 9, 84, 58, 21], ⟨469, false, (593029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [59, 18, 39, 85, 86, 83, 47], ⟨368, true, (128489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 43, 36, 12, 87, 84, 48], ⟨378, true, (242873/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [59, 32, 45, 86, 52, 91, 51], ⟨67, true, (148773/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [57, 15, 42, 46, 57], ⟨268, false, (293821/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 16, 43, 47, 52, 83, 82], ⟨456, true, (60719/250000)⟩⟩]
def state81 : List Endpoint := [⟨456, true, (60719/250000)⟩, ⟨268, false, (293821/1000000)⟩, ⟨67, true, (148773/1000000)⟩, ⟨378, true, (242873/1000000)⟩, ⟨368, true, (128489/1000000)⟩, ⟨469, false, (593029/1000000)⟩, ⟨146, false, (290329/500000)⟩, ⟨147, false, (45031/200000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [59, 77, 40, 26, 53, 84, 83], ⟨457, true, (128491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 48, 86, 40, 87, 52, 13], ⟨167, true, (18601/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [59, 79, 87, 5, 35, 32, 95], ⟨17, true, (4077/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [9, 1, 17, 85, 103, 102, 101], ⟨27, true, (140667/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 2, 18, 86, 87, 85, 54], ⟨579, true, (67419/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [61, 85, 42, 41, 48, 91, 9], ⟨367, true, (14101/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [35, 83, 24, 25, 17, 75], ⟨78, false, (36293/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [36, 84, 25, 26, 8, 66], ⟨278, false, (296423/500000)⟩⟩]
def state82 : List Endpoint := [⟨278, false, (296423/500000)⟩, ⟨78, false, (36293/62500)⟩, ⟨367, true, (14101/125000)⟩, ⟨579, true, (67419/500000)⟩, ⟨27, true, (140667/1000000)⟩, ⟨17, true, (4077/20000)⟩, ⟨167, true, (18601/125000)⟩, ⟨457, true, (128491/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 56, [10, 26], ⟨89, true, (381837/500000)⟩⟩, ⟨.polynomial 57, [24, 7], ⟨124, true, (763713/1000000)⟩⟩, ⟨.polynomial 58, [25, 28], ⟨249, true, (180739/250000)⟩⟩, ⟨.polynomial 59, [26, 29], ⟨289, true, (180739/250000)⟩⟩, ⟨.polynomial 60, [57, 14, 6], ⟨37, true, (384467/1000000)⟩⟩, ⟨.polynomial 102, [15, 105, 32], ⟨78, true, (427167/1000000)⟩⟩, ⟨.polynomial 66, [27, 29, 8], ⟨237, true, (22217/62500)⟩⟩, ⟨.polynomial 67, [28, 59, 56], ⟨239, true, (480067/1000000)⟩⟩]
def state83 : List Endpoint := [⟨239, true, (480067/1000000)⟩, ⟨237, true, (22217/62500)⟩, ⟨78, true, (427167/1000000)⟩, ⟨37, true, (384467/1000000)⟩, ⟨289, true, (180739/250000)⟩, ⟨249, true, (180739/250000)⟩, ⟨124, true, (763713/1000000)⟩, ⟨89, true, (381837/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 2, [106, 105, 16], ⟨245, true, (107219/250000)⟩⟩, ⟨.polynomial 68, [55, 57, 12], ⟨259, true, (119961/250000)⟩⟩, ⟨.polynomial 70, [33, 66, 37], ⟨278, true, (215371/500000)⟩⟩, ⟨.polynomial 71, [22, 104, 96], ⟨389, true, (428873/1000000)⟩⟩, ⟨.polynomial 104, [102, 34, 18], ⟨146, true, (213611/500000)⟩⟩, ⟨.polynomial 73, [35, 68, 39], ⟨469, true, (17231/40000)⟩⟩, ⟨.polynomial 74, [58, 42, 20], ⟨156, true, (384369/1000000)⟩⟩, ⟨.polynomial 75, [43, 18, 41], ⟨569, true, (355587/1000000)⟩⟩]
def state84 : List Endpoint := [⟨569, true, (355587/1000000)⟩, ⟨156, true, (384369/1000000)⟩, ⟨469, true, (17231/40000)⟩, ⟨146, true, (213611/500000)⟩, ⟨389, true, (428873/1000000)⟩, ⟨278, true, (215371/500000)⟩, ⟨259, true, (119961/250000)⟩, ⟨245, true, (107219/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 76, [124, 70, 123, 13, 89], ⟨29, true, (11247/100000)⟩⟩, ⟨.polynomial 111, [15, 40, 115, 59, 53], ⟨126, true, (101517/500000)⟩⟩, ⟨.polynomial 78, [9, 75, 16, 109, 90], ⟨145, true, (3311/25000)⟩⟩, ⟨.polynomial 105, [17, 108, 73, 0, 90], ⟨149, true, (26329/250000)⟩⟩, ⟨.polynomial 106, [126, 45, 120, 72, 38], ⟨268, true, (138673/1000000)⟩⟩, ⟨.polynomial 79, [124, 46, 121, 7, 39], ⟨468, true, (19599/100000)⟩⟩, ⟨.polynomial 80, [46, 110, 11, 112, 38], ⟨478, true, (24499/125000)⟩⟩, ⟨.polynomial 107, [47, 110, 71, 113, 39], ⟨479, true, (27737/200000)⟩⟩]
def state85 : List Endpoint := [⟨479, true, (27737/200000)⟩, ⟨478, true, (24499/125000)⟩, ⟨468, true, (19599/100000)⟩, ⟨268, true, (138673/1000000)⟩, ⟨149, true, (26329/250000)⟩, ⟨145, true, (3311/25000)⟩, ⟨126, true, (101517/500000)⟩, ⟨29, true, (11247/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨479, true, (27737/200000)⟩, ⟨478, true, (24499/125000)⟩, ⟨468, true, (19599/100000)⟩, ⟨268, true, (138673/1000000)⟩, ⟨149, true, (26329/250000)⟩, ⟨145, true, (3311/25000)⟩, ⟨126, true, (101517/500000)⟩, ⟨29, true, (11247/100000)⟩, ⟨569, true, (355587/1000000)⟩, ⟨156, true, (384369/1000000)⟩, ⟨146, true, (213611/500000)⟩, ⟨389, true, (428873/1000000)⟩, ⟨259, true, (119961/250000)⟩, ⟨245, true, (107219/250000)⟩, ⟨239, true, (480067/1000000)⟩, ⟨237, true, (22217/62500)⟩, ⟨78, true, (427167/1000000)⟩, ⟨37, true, (384467/1000000)⟩, ⟨289, true, (180739/250000)⟩, ⟨249, true, (180739/250000)⟩, ⟨124, true, (763713/1000000)⟩, ⟨89, true, (381837/500000)⟩, ⟨278, false, (296423/500000)⟩, ⟨78, false, (36293/62500)⟩, ⟨579, true, (67419/500000)⟩, ⟨27, true, (140667/1000000)⟩, ⟨17, true, (4077/20000)⟩, ⟨457, true, (128491/1000000)⟩, ⟨456, true, (60719/250000)⟩, ⟨67, true, (148773/1000000)⟩, ⟨378, true, (242873/1000000)⟩, ⟨368, true, (128489/1000000)⟩, ⟨469, false, (593029/1000000)⟩, ⟨146, false, (290329/500000)⟩, ⟨16, true, (50963/250000)⟩, ⟨169, true, (8757/62500)⟩, ⟨236, true, (134609/1000000)⟩, ⟨467, true, (92707/500000)⟩, ⟨267, true, (21611/200000)⟩, ⟨247, true, (49093/125000)⟩, ⟨689, true, (392731/1000000)⟩, ⟨679, true, (108051/1000000)⟩, ⟨678, true, (92697/500000)⟩, ⟨489, true, (184929/1000000)⟩, ⟨248, true, (92429/500000)⟩, ⟨148, true, (380223/1000000)⟩, ⟨134, true, (606249/1000000)⟩, ⟨689, false, (524927/1000000)⟩, ⟨58, true, (303111/500000)⟩, ⟨48, true, (380233/1000000)⟩, ⟨127, true, (64649/250000)⟩, ⟨157, true, (122863/1000000)⟩, ⟨279, true, (4749/25000)⟩, ⟨69, true, (32321/125000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52254621809/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52255073107/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (61609/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (61609/100000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 41, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 57, 61, 63, 64, 66, 68, 72, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 8, [95, 11, 21, 89, 57], ⟨38, true, (16709/125000)⟩⟩, ⟨.polynomial 81, [8, 77, 92, 19, 68], ⟨129, true, (112509/1000000)⟩⟩, ⟨.polynomial 112, [55, 77, 23, 43, 49], ⟨79, true, (50751/250000)⟩⟩, ⟨.polynomial 83, [92, 56, 14, 99, 17, 93, 60], ⟨36, true, (123877/1000000)⟩⟩, ⟨.polynomial 20, [17, 1, 85, 29, 23, 96, 63], ⟨47, true, (13893/62500)⟩⟩, ⟨.polynomial 85, [43, 26, 46, 100, 57, 95, 28], ⟨269, true, (192547/1000000)⟩⟩, ⟨.polynomial 86, [91, 96, 15, 5, 90, 54, 74], ⟨356, true, (219199/1000000)⟩⟩, ⟨.polynomial 88, [97, 59, 47, 32, 28, 45, 29], ⟨69, true, (131087/500000)⟩⟩]
def state86 : List Endpoint := [⟨69, true, (131087/500000)⟩, ⟨356, true, (219199/1000000)⟩, ⟨269, true, (192547/1000000)⟩, ⟨47, true, (13893/62500)⟩, ⟨36, true, (123877/1000000)⟩, ⟨79, true, (50751/250000)⟩, ⟨129, true, (112509/1000000)⟩, ⟨38, true, (16709/125000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 26, [84, 4, 29, 92, 99, 39, 76], ⟨369, true, (19511/125000)⟩⟩, ⟨.polynomial 89, [29, 40, 54, 45, 53, 93, 67], ⟨346, true, (200743/1000000)⟩⟩, ⟨.polynomial 28, [104, 90, 102, 56, 27, 15, 82], ⟨357, true, (21859/100000)⟩⟩, ⟨.polynomial 91, [49, 15, 52, 31, 5, 91, 44], ⟨279, true, (192551/1000000)⟩⟩, ⟨.polynomial 92, [101, 12, 23, 51, 26, 13, 69], ⟨347, true, (157117/500000)⟩⟩, ⟨.polynomial 30, [111, 64, 33, 105, 110, 40, 85], ⟨257, true, (155717/1000000)⟩⟩, ⟨.polynomial 94, [63, 38, 57, 106, 35, 41, 85], ⟨578, true, (50213/250000)⟩⟩, ⟨.polynomial 31, [104, 50, 26, 21, 33, 99, 80], ⟨168, true, (55559/250000)⟩⟩]
def state87 : List Endpoint := [⟨168, true, (55559/250000)⟩, ⟨578, true, (50213/250000)⟩, ⟨257, true, (155717/1000000)⟩, ⟨347, true, (157117/500000)⟩, ⟨279, true, (192551/1000000)⟩, ⟨357, true, (21859/100000)⟩, ⟨346, true, (200743/1000000)⟩, ⟨369, true, (19511/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 95, [29, 93, 97, 66, 28, 96, 78], ⟨157, true, (123857/1000000)⟩⟩, ⟨.polynomial 96, [30, 57, 98, 20, 29, 19, 79], ⟨568, true, (4909/15625)⟩⟩, ⟨.polynomial 97, [38, 59, 98, 12, 57, 53, 50], ⟨127, true, (262137/1000000)⟩⟩, ⟨.polynomial 113, [15, 53, 103], ⟨13, true, (420729/1000000)⟩⟩, ⟨.polynomial 98, [15, 46, 100], ⟨14, true, (259569/500000)⟩⟩, ⟨.polynomial 36, [113, 47, 4], ⟨15, true, (420707/1000000)⟩⟩, ⟨.polynomial 38, [56, 112, 6], ⟨18, true, (32443/62500)⟩⟩, ⟨.polynomial 108, [113, 15, 90], ⟨689, false, (521321/1000000)⟩⟩]
def state88 : List Endpoint := [⟨689, false, (521321/1000000)⟩, ⟨18, true, (32443/62500)⟩, ⟨15, true, (420707/1000000)⟩, ⟨14, true, (259569/500000)⟩, ⟨13, true, (420729/1000000)⟩, ⟨127, true, (262137/1000000)⟩, ⟨568, true, (4909/15625)⟩, ⟨157, true, (123857/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨689, false, (521321/1000000)⟩, ⟨18, true, (32443/62500)⟩, ⟨15, true, (420707/1000000)⟩, ⟨14, true, (259569/500000)⟩, ⟨13, true, (420729/1000000)⟩, ⟨127, true, (262137/1000000)⟩, ⟨568, true, (4909/15625)⟩, ⟨157, true, (123857/1000000)⟩, ⟨578, true, (50213/250000)⟩, ⟨257, true, (155717/1000000)⟩, ⟨347, true, (157117/500000)⟩, ⟨279, true, (192551/1000000)⟩, ⟨357, true, (21859/100000)⟩, ⟨346, true, (200743/1000000)⟩, ⟨369, true, (19511/125000)⟩, ⟨69, true, (131087/500000)⟩, ⟨356, true, (219199/1000000)⟩, ⟨269, true, (192547/1000000)⟩, ⟨36, true, (123877/1000000)⟩, ⟨79, true, (50751/250000)⟩, ⟨129, true, (112509/1000000)⟩, ⟨479, true, (27737/200000)⟩, ⟨268, true, (138673/1000000)⟩, ⟨149, true, (26329/250000)⟩, ⟨126, true, (101517/500000)⟩, ⟨569, true, (355587/1000000)⟩, ⟨146, true, (213611/500000)⟩, ⟨389, true, (428873/1000000)⟩, ⟨245, true, (107219/250000)⟩, ⟨237, true, (22217/62500)⟩, ⟨78, true, (427167/1000000)⟩, ⟨124, true, (763713/1000000)⟩, ⟨89, true, (381837/500000)⟩, ⟨579, true, (67419/500000)⟩, ⟨27, true, (140667/1000000)⟩, ⟨17, true, (4077/20000)⟩, ⟨457, true, (128491/1000000)⟩, ⟨456, true, (60719/250000)⟩, ⟨67, true, (148773/1000000)⟩, ⟨378, true, (242873/1000000)⟩, ⟨16, true, (50963/250000)⟩, ⟨467, true, (92707/500000)⟩, ⟨267, true, (21611/200000)⟩, ⟨247, true, (49093/125000)⟩, ⟨679, true, (108051/1000000)⟩, ⟨678, true, (92697/500000)⟩, ⟨158, false, (25393161883/31500500000)⟩, ⟨389, false, (15761060746151/25100000000000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25393862173/31500500000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 27, 28, 30, 32, 34, 35, 37, 39, 40, 44, 45, 48, 49, 50, 51, 52, 53, 54, 58, 61, 62, 63, 65, 66, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 115, [19, 57, 63], ⟨78, false, (580491/1000000)⟩⟩, ⟨.polynomial 109, [55, 6, 69], ⟨247, false, (260679/500000)⟩⟩, ⟨.polynomial 119, [45, 55, 13], ⟨479, false, (182/625)⟩⟩, ⟨.polynomial 45, [45, 25, 48], ⟨278, true, (216061/500000)⟩⟩, ⟨.polynomial 51, [45, 25, 48], ⟨469, true, (8643/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 18, 85, 23, 84, 17, 41], ⟨567, true, (56471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 78, 46, 24, 36, 45, 72], ⟨678, true, (186379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 79, 47, 25, 26, 78, 72], ⟨679, true, (217/2000)⟩⟩]
def state89 : List Endpoint := [⟨679, true, (217/2000)⟩, ⟨678, true, (186379/1000000)⟩, ⟨567, true, (56471/500000)⟩, ⟨469, true, (8643/20000)⟩, ⟨278, true, (216061/500000)⟩, ⟨479, false, (182/625)⟩, ⟨247, false, (260679/500000)⟩, ⟨78, false, (580491/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 80, 48, 26, 40, 35, 72], ⟨689, true, (393587/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 16, 44, 88, 93, 37, 40], ⟨247, true, (393593/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 17, 45, 89, 92, 84, 34], ⟨267, true, (21701/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [70, 44, 30, 90, 91, 48, 6], ⟨467, true, (186889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 89, 50, 97, 41, 88], ⟨236, true, (2701/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [12, 6, 90, 51, 91, 78, 77], ⟨169, true, (140669/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [71, 5, 29, 91, 71], ⟨68, false, (110367/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [72, 6, 30, 92, 72], ⟨69, false, (97477/250000)⟩⟩]
def state90 : List Endpoint := [⟨69, false, (97477/250000)⟩, ⟨68, false, (110367/500000)⟩, ⟨169, true, (140669/1000000)⟩, ⟨236, true, (2701/20000)⟩, ⟨467, true, (186889/1000000)⟩, ⟨267, true, (21701/200000)⟩, ⟨247, true, (393593/1000000)⟩, ⟨689, true, (393587/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [72, 88, 40, 3, 12, 55, 82], ⟨678, true, (186891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [72, 54, 91, 92, 100, 20, 19], ⟨16, true, (204643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [72, 86, 23, 8, 72], ⟨127, false, (194951/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [73, 87, 24, 9, 73], ⟨147, false, (44153/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [18, 8, 9, 95, 74, 0], ⟨146, false, (577109/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [19, 9, 10, 96, 74, 18], ⟨469, false, (294837/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 17, 39, 97, 98, 95, 49], ⟨368, true, (128637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 44, 34, 13, 99, 96, 50], ⟨378, true, (9753/40000)⟩⟩]
def state91 : List Endpoint := [⟨378, true, (9753/40000)⟩, ⟨368, true, (128637/1000000)⟩, ⟨469, false, (294837/500000)⟩, ⟨146, false, (577109/1000000)⟩, ⟨147, false, (44153/200000)⟩, ⟨127, false, (194951/500000)⟩, ⟨16, true, (204643/1000000)⟩, ⟨678, true, (186891/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [75, 30, 46, 98, 58, 103, 54], ⟨67, true, (149461/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [74, 16, 42, 47, 74], ⟨268, false, (290361/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [75, 17, 43, 48, 54, 96, 95], ⟨456, true, (15239/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 48, 98, 37, 99, 53, 13], ⟨167, true, (4671/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [75, 91, 99, 4, 32, 29, 106], ⟨17, true, (51161/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [8, 1, 17, 97, 113, 112, 111], ⟨27, true, (70587/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 2, 18, 98, 99, 97, 55], ⟨579, true, (27063/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [77, 97, 39, 38, 47, 103, 8], ⟨367, true, (56517/500000)⟩⟩]
def state92 : List Endpoint := [⟨367, true, (56517/500000)⟩, ⟨579, true, (27063/200000)⟩, ⟨27, true, (70587/500000)⟩, ⟨17, true, (51161/250000)⟩, ⟨167, true, (4671/31250)⟩, ⟨456, true, (15239/62500)⟩, ⟨268, false, (290361/1000000)⟩, ⟨67, true, (149461/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨367, true, (56517/500000)⟩, ⟨579, true, (27063/200000)⟩, ⟨27, true, (70587/500000)⟩, ⟨17, true, (51161/250000)⟩, ⟨167, true, (4671/31250)⟩, ⟨456, true, (15239/62500)⟩, ⟨268, false, (290361/1000000)⟩, ⟨67, true, (149461/1000000)⟩, ⟨378, true, (9753/40000)⟩, ⟨368, true, (128637/1000000)⟩, ⟨469, false, (294837/500000)⟩, ⟨146, false, (577109/1000000)⟩, ⟨127, false, (194951/500000)⟩, ⟨16, true, (204643/1000000)⟩, ⟨678, true, (186891/1000000)⟩, ⟨69, false, (97477/250000)⟩, ⟨68, false, (110367/500000)⟩, ⟨169, true, (140669/1000000)⟩, ⟨236, true, (2701/20000)⟩, ⟨467, true, (186889/1000000)⟩, ⟨267, true, (21701/200000)⟩, ⟨247, true, (393593/1000000)⟩, ⟨689, true, (393587/1000000)⟩, ⟨679, true, (217/2000)⟩, ⟨567, true, (56471/500000)⟩, ⟨247, false, (260679/500000)⟩, ⟨689, false, (521321/1000000)⟩, ⟨127, true, (262137/1000000)⟩, ⟨257, true, (155717/1000000)⟩, ⟨279, true, (192551/1000000)⟩, ⟨369, true, (19511/125000)⟩, ⟨69, true, (131087/500000)⟩, ⟨269, true, (192547/1000000)⟩, ⟨129, true, (112509/1000000)⟩, ⟨479, true, (27737/200000)⟩, ⟨268, true, (138673/1000000)⟩, ⟨149, true, (26329/250000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 30, 32, 37, 41, 43, 46, 47, 49, 52, 53, 54, 55, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [26, 51, 23, 14, 16, 46], ⟨78, false, (577091/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [27, 52, 24, 15, 7, 39], ⟨278, false, (73689/125000)⟩⟩, ⟨.polynomial 56, [9, 25], ⟨89, true, (764811/1000000)⟩⟩, ⟨.polynomial 57, [23, 7], ⟨124, true, (764827/1000000)⟩⟩, ⟨.polynomial 102, [11, 69, 18], ⟨78, true, (53669/125000)⟩⟩, ⟨.polynomial 66, [23, 25, 5], ⟨237, true, (356589/1000000)⟩⟩, ⟨.polynomial 67, [24, 38, 36], ⟨239, true, (96737/200000)⟩⟩, ⟨.polynomial 2, [70, 69, 12], ⟨245, true, (6716/15625)⟩⟩]
def state93 : List Endpoint := [⟨245, true, (6716/15625)⟩, ⟨239, true, (96737/200000)⟩, ⟨237, true, (356589/1000000)⟩, ⟨78, true, (53669/125000)⟩, ⟨124, true, (764827/1000000)⟩, ⟨89, true, (764811/1000000)⟩, ⟨278, false, (73689/125000)⟩, ⟨78, false, (577091/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 120, [29, 37, 42], ⟨249, true, (724829/1000000)⟩⟩, ⟨.polynomial 68, [37, 38, 10], ⟨259, true, (483583/1000000)⟩⟩, ⟨.polynomial 70, [30, 45, 24], ⟨278, true, (434069/1000000)⟩⟩, ⟨.polynomial 121, [46, 43, 33], ⟨289, true, (724807/1000000)⟩⟩, ⟨.polynomial 71, [20, 71, 63], ⟨389, true, (17193/40000)⟩⟩, ⟨.polynomial 104, [69, 32, 17], ⟨146, true, (429361/1000000)⟩⟩, ⟨.polynomial 73, [33, 48, 37], ⟨469, true, (217037/500000)⟩⟩, ⟨.polynomial 75, [39, 16, 38], ⟨569, true, (356757/1000000)⟩⟩]
def state94 : List Endpoint := [⟨569, true, (356757/1000000)⟩, ⟨469, true, (217037/500000)⟩, ⟨146, true, (429361/1000000)⟩, ⟨389, true, (17193/40000)⟩, ⟨289, true, (724807/1000000)⟩, ⟨278, true, (434069/1000000)⟩, ⟨259, true, (483583/1000000)⟩, ⟨249, true, (724829/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 76, [88, 49, 87, 7, 59], ⟨29, true, (1409/12500)⟩⟩, ⟨.polynomial 111, [13, 37, 80, 44, 42], ⟨126, true, (41187/200000)⟩⟩, ⟨.polynomial 78, [10, 54, 14, 75, 60], ⟨145, true, (132797/1000000)⟩⟩, ⟨.polynomial 105, [15, 74, 52, 0, 60], ⟨149, true, (105519/1000000)⟩⟩, ⟨.polynomial 106, [90, 42, 85, 52, 35], ⟨268, true, (139803/1000000)⟩⟩, ⟨.polynomial 79, [89, 43, 86, 6, 36], ⟨468, true, (197411/1000000)⟩⟩, ⟨.polynomial 80, [43, 76, 11, 78, 34], ⟨478, true, (39483/200000)⟩⟩, ⟨.polynomial 107, [44, 76, 52, 79, 35], ⟨479, true, (139807/1000000)⟩⟩]
def state95 : List Endpoint := [⟨479, true, (139807/1000000)⟩, ⟨478, true, (39483/200000)⟩, ⟨468, true, (197411/1000000)⟩, ⟨268, true, (139803/1000000)⟩, ⟨149, true, (105519/1000000)⟩, ⟨145, true, (132797/1000000)⟩, ⟨126, true, (41187/200000)⟩, ⟨29, true, (1409/12500)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 81, [7, 76, 90, 12, 70], ⟨129, true, (22557/200000)⟩⟩, ⟨.polynomial 112, [56, 76, 22, 48, 51], ⟨79, true, (102973/500000)⟩⟩, ⟨.polynomial 83, [90, 57, 13, 96, 19, 91, 64], ⟨36, true, (24949/200000)⟩⟩, ⟨.polynomial 20, [19, 1, 84, 29, 18, 94, 66], ⟨47, true, (224517/1000000)⟩⟩, ⟨.polynomial 85, [48, 25, 51, 97, 57, 93, 27], ⟨269, true, (97529/500000)⟩⟩, ⟨.polynomial 88, [94, 58, 51, 31, 26, 49, 27], ⟨69, true, (265401/1000000)⟩⟩, ⟨.polynomial 26, [82, 3, 27, 90, 96, 39, 77], ⟨369, true, (19571/125000)⟩⟩, ⟨.polynomial 91, [51, 11, 54, 27, 2, 87, 42], ⟨279, true, (24383/125000)⟩⟩]
def state96 : List Endpoint := [⟨279, true, (24383/125000)⟩, ⟨369, true, (19571/125000)⟩, ⟨69, true, (265401/1000000)⟩, ⟨269, true, (97529/500000)⟩, ⟨47, true, (224517/1000000)⟩, ⟨36, true, (24949/200000)⟩, ⟨79, true, (102973/500000)⟩, ⟨129, true, (22557/200000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 92, [96, 8, 19, 53, 25, 9, 70], ⟨347, true, (31679/100000)⟩⟩, ⟨.polynomial 95, [25, 86, 90, 60, 23, 89, 75], ⟨157, true, (12473/100000)⟩⟩, ⟨.polynomial 96, [26, 56, 91, 13, 24, 12, 76], ⟨568, true, (316761/1000000)⟩⟩, ⟨.polynomial 97, [31, 58, 91, 6, 56, 52, 45], ⟨127, true, (33173/125000)⟩⟩, ⟨.polynomial 98, [8, 39, 92], ⟨14, true, (522161/1000000)⟩⟩, ⟨.polynomial 36, [104, 40, 3], ⟨15, true, (211187/500000)⟩⟩, ⟨.polynomial 108, [103, 8, 84], ⟨689, false, (259047/500000)⟩⟩, ⟨.polynomial 109, [82, 3, 95], ⟨247, false, (518111/1000000)⟩⟩]
def state97 : List Endpoint := [⟨247, false, (518111/1000000)⟩, ⟨689, false, (259047/500000)⟩, ⟨15, true, (211187/500000)⟩, ⟨14, true, (522161/1000000)⟩, ⟨127, true, (33173/125000)⟩, ⟨568, true, (316761/1000000)⟩, ⟨157, true, (12473/100000)⟩, ⟨347, true, (31679/100000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨247, false, (518111/1000000)⟩, ⟨689, false, (259047/500000)⟩, ⟨15, true, (211187/500000)⟩, ⟨14, true, (522161/1000000)⟩, ⟨127, true, (33173/125000)⟩, ⟨568, true, (316761/1000000)⟩, ⟨157, true, (12473/100000)⟩, ⟨347, true, (31679/100000)⟩, ⟨279, true, (24383/125000)⟩, ⟨369, true, (19571/125000)⟩, ⟨69, true, (265401/1000000)⟩, ⟨269, true, (97529/500000)⟩, ⟨36, true, (24949/200000)⟩, ⟨79, true, (102973/500000)⟩, ⟨129, true, (22557/200000)⟩, ⟨479, true, (139807/1000000)⟩, ⟨268, true, (139803/1000000)⟩, ⟨149, true, (105519/1000000)⟩, ⟨126, true, (41187/200000)⟩, ⟨569, true, (356757/1000000)⟩, ⟨146, true, (429361/1000000)⟩, ⟨389, true, (17193/40000)⟩, ⟨245, true, (6716/15625)⟩, ⟨237, true, (356589/1000000)⟩, ⟨78, true, (53669/125000)⟩, ⟨124, true, (764827/1000000)⟩, ⟨89, true, (764811/1000000)⟩, ⟨78, false, (577091/1000000)⟩, ⟨579, true, (27063/200000)⟩, ⟨27, true, (70587/500000)⟩, ⟨17, true, (51161/250000)⟩, ⟨456, true, (15239/62500)⟩, ⟨67, true, (149461/1000000)⟩, ⟨378, true, (9753/40000)⟩, ⟨16, true, (204643/1000000)⟩, ⟨678, true, (186891/1000000)⟩, ⟨467, true, (186889/1000000)⟩, ⟨267, true, (21701/200000)⟩, ⟨679, true, (217/2000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (15761777849973/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 22, 24, 26, 27, 32, 34, 35, 36, 37, 39, 41, 42, 43, 45, 47, 48, 53, 54, 59, 60, 63, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 45, [37, 16, 35], ⟨278, true, (435199/1000000)⟩⟩, ⟨.polynomial 51, [37, 16, 39], ⟨469, true, (108799/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [52, 62, 36, 14, 26, 35, 56], ⟨678, true, (93581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [53, 63, 37, 15, 16, 62, 56], ⟨679, true, (21783/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [54, 64, 38, 16, 30, 25, 56], ⟨689, true, (197111/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [54, 11, 35, 72, 77, 27, 30], ⟨247, true, (24639/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 12, 36, 73, 76, 68, 24], ⟨267, true, (108913/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [55, 35, 20, 74, 75, 38, 5], ⟨467, true, (188283/1000000)⟩⟩]
def state98 : List Endpoint := [⟨467, true, (188283/1000000)⟩, ⟨267, true, (108913/1000000)⟩, ⟨247, true, (24639/62500)⟩, ⟨689, true, (197111/500000)⟩, ⟨679, true, (21783/200000)⟩, ⟨678, true, (93581/500000)⟩, ⟨469, true, (108799/250000)⟩, ⟨278, true, (435199/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [35, 5, 73, 40, 81, 31, 72], ⟨236, true, (67739/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [36, 6, 74, 41, 75, 62, 61], ⟨169, true, (35293/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [57, 5, 20, 75, 57], ⟨68, false, (27109/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [58, 6, 21, 76, 58], ⟨69, false, (389273/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [58, 72, 30, 3, 11, 45, 66], ⟨678, true, (188281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [58, 44, 75, 76, 84, 16, 15], ⟨16, true, (102669/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [58, 70, 18, 8, 58], ⟨147, false, (216887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [15, 7, 8, 78, 59, 0], ⟨146, false, (573847/1000000)⟩⟩]
def state99 : List Endpoint := [⟨146, false, (573847/1000000)⟩, ⟨147, false, (216887/1000000)⟩, ⟨16, true, (102669/500000)⟩, ⟨678, true, (188281/1000000)⟩, ⟨69, false, (389273/1000000)⟩, ⟨68, false, (27109/125000)⟩, ⟨169, true, (35293/250000)⟩, ⟨236, true, (67739/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨146, false, (573847/1000000)⟩, ⟨16, true, (102669/500000)⟩, ⟨678, true, (188281/1000000)⟩, ⟨69, false, (389273/1000000)⟩, ⟨68, false, (27109/125000)⟩, ⟨169, true, (35293/250000)⟩, ⟨236, true, (67739/500000)⟩, ⟨467, true, (188283/1000000)⟩, ⟨267, true, (108913/1000000)⟩, ⟨247, true, (24639/62500)⟩, ⟨689, true, (197111/500000)⟩, ⟨679, true, (21783/200000)⟩, ⟨247, false, (518111/1000000)⟩, ⟨689, false, (259047/500000)⟩, ⟨127, true, (33173/125000)⟩, ⟨568, true, (316761/1000000)⟩, ⟨347, true, (31679/100000)⟩, ⟨279, true, (24383/125000)⟩, ⟨369, true, (19571/125000)⟩, ⟨69, true, (265401/1000000)⟩, ⟨269, true, (97529/500000)⟩, ⟨129, true, (22557/200000)⟩, ⟨479, true, (139807/1000000)⟩, ⟨268, true, (139803/1000000)⟩, ⟨149, true, (105519/1000000)⟩, ⟨569, true, (356757/1000000)⟩, ⟨146, true, (429361/1000000)⟩, ⟨389, true, (17193/40000)⟩, ⟨245, true, (6716/15625)⟩, ⟨78, true, (53669/125000)⟩, ⟨27, true, (70587/500000)⟩, ⟨349, false, (5138720371/6300100000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (5138720371/6300100000)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 20, 21, 23, 24, 25, 26, 27, 30, 31, 32, 33, 35, 36, 37, 38, 40, 45, 55, 56, 57, 58, 59, 63, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [35, 22, 17, 9, 49, 46, 27], ⟨378, true, (48899/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [34, 16, 24, 48, 31, 52, 30], ⟨67, true, (75029/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [34, 12, 22, 25, 30, 45, 44], ⟨456, true, (244493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [34, 25, 47, 19, 48, 29, 8], ⟨167, true, (7503/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 0, 11, 45, 46, 44, 29], ⟨579, true, (27149/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [18, 43, 16, 7, 9, 41], ⟨78, false, (573831/1000000)⟩⟩, ⟨.polynomial 56, [4, 17], ⟨89, true, (765823/1000000)⟩⟩, ⟨.polynomial 57, [15, 3], ⟨124, true, (765823/1000000)⟩⟩]
def state100 : List Endpoint := [⟨124, true, (765823/1000000)⟩, ⟨89, true, (765823/1000000)⟩, ⟨78, false, (573831/1000000)⟩, ⟨579, true, (27149/200000)⟩, ⟨167, true, (7503/50000)⟩, ⟨456, true, (244493/1000000)⟩, ⟨67, true, (75029/500000)⟩, ⟨378, true, (48899/200000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 102, [6, 58, 10], ⟨78, true, (431339/1000000)⟩⟩, ⟨.polynomial 67, [15, 29, 27], ⟨239, true, (7611/15625)⟩⟩, ⟨.polynomial 2, [58, 57, 7], ⟨245, true, (430493/1000000)⟩⟩, ⟨.polynomial 71, [10, 55, 49], ⟨389, true, (86099/200000)⟩⟩, ⟨.polynomial 104, [53, 19, 8], ⟨146, true, (431343/1000000)⟩⟩, ⟨.polynomial 73, [20, 35, 24], ⟨469, true, (87401/200000)⟩⟩, ⟨.polynomial 111, [6, 22, 62, 28, 26], ⟨126, true, (10431/50000)⟩⟩, ⟨.polynomial 78, [4, 39, 7, 57, 50], ⟨145, true, (133083/1000000)⟩⟩]
def state101 : List Endpoint := [⟨145, true, (133083/1000000)⟩, ⟨126, true, (10431/50000)⟩, ⟨469, true, (87401/200000)⟩, ⟨146, true, (431343/1000000)⟩, ⟨389, true, (86099/200000)⟩, ⟨245, true, (430493/1000000)⟩, ⟨239, true, (7611/15625)⟩, ⟨78, true, (431339/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨145, true, (133083/1000000)⟩, ⟨126, true, (10431/50000)⟩, ⟨469, true, (87401/200000)⟩, ⟨146, true, (431343/1000000)⟩, ⟨389, true, (86099/200000)⟩, ⟨239, true, (7611/15625)⟩, ⟨78, true, (431339/1000000)⟩, ⟨124, true, (765823/1000000)⟩, ⟨89, true, (765823/1000000)⟩, ⟨78, false, (573831/1000000)⟩, ⟨579, true, (27149/200000)⟩, ⟨146, false, (573847/1000000)⟩, ⟨16, true, (102669/500000)⟩, ⟨69, false, (389273/1000000)⟩, ⟨236, true, (67739/500000)⟩, ⟨267, true, (108913/1000000)⟩, ⟨689, true, (197111/500000)⟩, ⟨679, true, (21783/200000)⟩, ⟨689, false, (259047/500000)⟩, ⟨279, true, (24383/125000)⟩, ⟨69, true, (265401/1000000)⟩, ⟨129, true, (22557/200000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2055539503/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (6751149/62750000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 16, 17, 19, 22, 24, 26, 27, 29, 33, 35, 37, 48, 50, 53, 54, 55, 56, 57, 61, 63, 65, 66, 67, 68, 69, 70] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 105, [7, 27, 21, 0, 23], ⟨149, true, (105717/1000000)⟩⟩, ⟨.polynomial 79, [35, 17, 33, 3, 14], ⟨468, true, (39717/200000)⟩⟩, ⟨.polynomial 112, [22, 27, 10, 19, 20], ⟨79, true, (208633/1000000)⟩⟩, ⟨.polynomial 83, [34, 23, 7, 39, 8, 35, 25], ⟨36, true, (125521/1000000)⟩⟩, ⟨.polynomial 85, [19, 12, 21, 39, 23, 36, 13], ⟨269, true, (197387/1000000)⟩⟩, ⟨.polynomial 91, [20, 4, 22, 12, 0, 33, 16], ⟨279, true, (39481/200000)⟩⟩, ⟨.polynomial 35, [40, 38, 4], ⟨48, true, (76917/200000)⟩⟩, ⟨.polynomial 37, [40, 4, 17], ⟨59, true, (218689/500000)⟩⟩]
def state102 : List Endpoint := [⟨59, true, (218689/500000)⟩, ⟨48, true, (76917/200000)⟩, ⟨279, true, (39481/200000)⟩, ⟨269, true, (197387/1000000)⟩, ⟨36, true, (125521/1000000)⟩, ⟨79, true, (208633/1000000)⟩, ⟨468, true, (39717/200000)⟩, ⟨149, true, (105717/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 41, [22, 9, 37], ⟨123, true, (218549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [33, 38, 21, 5, 17, 13, 35], ⟨689, true, (98683/250000)⟩⟩]
def state103 : List Endpoint := [⟨689, true, (98683/250000)⟩, ⟨123, true, (218549/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-76917/200000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-765823/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-218689/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-218549/500000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-765823/1000000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-39481/200000),[])]
def factor6 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-431339/1000000),[])]
def factor8 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-431343/1000000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12]), ((-98683/250000),[])]
def factor10 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (76917/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((76917/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (765823/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((765823/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (218689/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((218689/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (218549/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((218549/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (765823/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((765823/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (39481/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((39481/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (431339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((431339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (431343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((431343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (98683/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)
    change (((98683/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(301287/1000000)), ((31/251),(75561/200000)), ((311257/500000),(220/251)), ((50809/100000),(220/251)), ((311257/500000),(220/251)), ((349311/500000),(220/251)), ((324543/1000000),(110777/200000)), ((43301/200000),(8809/20000)), ((32091/100000),(110777/200000)), ((138711/250000),(156699/200000)), ((436867/500000),1), ((31/251),(49191/100000)), ((31/251),(188743/500000)), ((55583/62500),1)]

def box0 : Box := [((31/251),(303141/1000000)), ((31/251),(75561/200000)), ((61609/100000),(220/251)), ((50809/100000),(220/251)), ((311257/500000),(220/251)), ((346657/500000),(220/251)), ((20197/62500),(110777/200000)), ((43301/200000),(223619/500000)), ((158289/500000),(110777/200000)), ((550651/1000000),(156699/200000)), ((436867/500000),1), ((31/251),(49191/100000)), ((31/251),(188743/500000)), ((55583/62500),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(50809/100000)⟩, ⟨0,11,false,(49191/100000)⟩, ⟨1,0,false,(303141/1000000)⟩, ⟨1,10,true,(436867/500000)⟩, ⟨1,13,true,(55583/62500)⟩, ⟨2,4,true,(311257/500000)⟩, ⟨2,12,false,(188743/500000)⟩, ⟨3,1,false,(75561/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(303141/1000000)), ((31/251),(75561/200000)), ((311257/500000),(220/251)), ((50809/100000),(220/251)), ((311257/500000),(220/251)), ((349311/500000),(220/251)), ((324543/1000000),(110777/200000)), ((43301/200000),(8809/20000)), ((32091/100000),(110777/200000)), ((138711/250000),(156699/200000)), ((436867/500000),1), ((31/251),(49191/100000)), ((31/251),(188743/500000)), ((55583/62500),1)]
def cutGroup1 : List Cut := [⟨3,2,true,(124439/200000)⟩, ⟨4,5,true,(349311/500000)⟩, ⟨5,8,true,(32091/100000)⟩, ⟨6,6,true,(324543/1000000)⟩, ⟨7,9,true,(138711/250000)⟩, ⟨8,7,false,(13911/31250)⟩, ⟨9,7,false,(8809/20000)⟩, ⟨10,2,true,(311257/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨1,0,false,(301287/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR hQRS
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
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
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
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
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  exact coordinate_bounds p hbox hs hstate103


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-63632198367/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((3265085430251/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8088490392351/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-115958151483/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((84754441759/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-343647799/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2004921609621/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((309229661517/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-47136929319/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-7631959159/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-21218283733/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1790002641713/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1014993511517/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-8926009471/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((11668297823861/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-112883928341793/15750250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (2,7,5) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (1372815873/12600200000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66718541/125500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1723073/15687500)⟩, ⟨128, true, (49337574684669/125500000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (29625778475677/62750000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (2550175497/20000000000)⟩, ⟨16, true, (25790458581/200000000000)⟩, ⟨58, true, (87201004/196878125)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (79467/200000)⟩, ⟨45, true, (12256685853/63001000000)⟩, ⟨39, true, (50610949761787/125500000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨29, true, (1723073/15687500)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5831890717/31500500000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (32534384524323/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((32534384524323/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25372511109/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25372511109/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (7818060614837/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((7818060614837/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25668609283/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25668609283/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (5222755171/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((5222755171/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (25668609283/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((25668609283/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10267940141/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10267940141/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (7818060614837/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((7818060614837/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (5222755171/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((5222755171/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (50744314147/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50744314147/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (26033875101243/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((26033875101243/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1372815873/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1372815873/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (311257/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-311257/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (66718541/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-66718541/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (1723073/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-1723073/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (49337574684669/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-49337574684669/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (29625778475677/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-29625778475677/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (2550175497/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-2550175497/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (25790458581/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-25790458581/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (87201004/196878125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-87201004/196878125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (79467/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-79467/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12256685853/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12256685853/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (50610949761787/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-50610949761787/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (311257/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-311257/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (1723073/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-1723073/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (13542877/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-13542877/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5831890717/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5831890717/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,2,3,1,8⟩
def clause : Clause := [[(-1,[239, 189]), (-1,[129, 389]), (1,[289, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 8 2 4 5 9
def clause : Clause := [[(-1,[245, 89]), (-1,[459, 28]), (-1,[259, 48]), (1,[249, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 7 0 6 8 9
def clause : Clause := [[(-1,[68, 279]), (-1,[689, 27]), (-1,[89, 267]), (1,[69, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 7 0 2 8 9
def clause : Clause := [[(-1,[28, 379]), (1,[289, 37]), (-1,[89, 237]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    signed_clause hs C110.terms (by simpa [C110.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 70, 47], ⟨13, true, (39369/125000)⟩⟩, ⟨.polynomial 1, [73, 70, 35], ⟨15, true, (78377/250000)⟩⟩, ⟨.polynomial 2, [62, 58, 44], ⟨245, true, (294951/1000000)⟩⟩, ⟨.polynomial 3, [64, 59, 63, 60, 14], ⟨126, true, (174089/1000000)⟩⟩, ⟨.polynomial 4, [64, 59, 62, 60, 15], ⟨269, true, (72629/500000)⟩⟩, ⟨.polynomial 5, [85, 52, 84, 53, 27], ⟨356, true, (87719/500000)⟩⟩, ⟨.polynomial 6, [65, 41, 64, 43, 16], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [93, 1, 87, 63, 21], ⟨56, true, (6001/50000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (6001/50000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨356, true, (87719/500000)⟩, ⟨269, true, (72629/500000)⟩, ⟨126, true, (174089/1000000)⟩, ⟨245, true, (294951/1000000)⟩, ⟨15, true, (78377/250000)⟩, ⟨13, true, (39369/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 52, 73, 71, 12], ⟨38, true, (53993/500000)⟩⟩, ⟨.polynomial 9, [91, 35, 76, 60, 24], ⟨268, true, (53993/500000)⟩⟩, ⟨.polynomial 10, [73, 38, 64, 54, 14], ⟨138, true, (154741/1000000)⟩⟩, ⟨.polynomial 11, [88, 39, 79, 55, 26], ⟨139, true, (15797/100000)⟩⟩, ⟨.polynomial 12, [89, 37, 77, 57, 14], ⟨79, true, (16381/100000)⟩⟩, ⟨.polynomial 13, [75, 38, 64, 58, 15], ⟨279, true, (72629/500000)⟩⟩, ⟨.polynomial 14, [72, 47, 67, 53, 20], ⟨149, true, (1241/12500)⟩⟩, ⟨.polynomial 15, [44, 95, 60, 13, 3, 87, 32], ⟨137, true, (30831/200000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (30831/200000)⟩, ⟨149, true, (1241/12500)⟩, ⟨279, true, (72629/500000)⟩, ⟨79, true, (16381/100000)⟩, ⟨139, true, (15797/100000)⟩, ⟨138, true, (154741/1000000)⟩, ⟨268, true, (53993/500000)⟩, ⟨38, true, (53993/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [41, 96, 60, 88, 61, 87, 33], ⟨378, true, (37889/200000)⟩⟩, ⟨.polynomial 17, [54, 88, 47, 93, 53, 89, 36], ⟨478, true, (6457/50000)⟩⟩, ⟨.polynomial 18, [43, 10, 44, 90, 45, 89, 35], ⟨678, true, (59319/500000)⟩⟩, ⟨.polynomial 19, [16, 6, 58, 102, 77, 91, 25], ⟨47, true, (80683/500000)⟩⟩, ⟨.polynomial 20, [70, 87, 58, 11, 67, 93, 36], ⟨346, true, (140129/1000000)⟩⟩, ⟨.polynomial 21, [88, 76, 47, 107, 86, 77, 28], ⟨69, true, (43609/250000)⟩⟩, ⟨.polynomial 22, [96, 11, 89, 72, 95, 69, 44], ⟨468, true, (13603/100000)⟩⟩, ⟨.polynomial 23, [20, 70, 79, 73, 83, 71, 36], ⟨456, true, (6381/31250)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (6381/31250)⟩, ⟨468, true, (13603/100000)⟩, ⟨69, true, (43609/250000)⟩, ⟨346, true, (140129/1000000)⟩, ⟨47, true, (80683/500000)⟩, ⟨678, true, (59319/500000)⟩, ⟨478, true, (6457/50000)⟩, ⟨378, true, (37889/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [84, 8, 76, 74, 83, 71, 37], ⟨467, true, (135947/1000000)⟩⟩, ⟨.polynomial 25, [53, 104, 90, 72, 93, 71, 41], ⟨369, true, (131659/1000000)⟩⟩, ⟨.polynomial 26, [87, 71, 63, 88, 85, 14, 29], ⟨127, true, (33027/200000)⟩⟩, ⟨.polynomial 27, [107, 64, 99, 77, 105, 70, 48], ⟨357, true, (94153/500000)⟩⟩, ⟨.polynomial 28, [100, 64, 94, 71, 99, 65, 49], ⟨578, true, (33731/250000)⟩⟩, ⟨.polynomial 29, [116, 63, 90, 101, 114, 70, 50], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 30, [93, 61, 74, 26, 81, 77, 42], ⟨168, true, (20213/125000)⟩⟩, ⟨.polynomial 31, [113, 58, 96, 83, 112, 12, 35], ⟨67, true, (99953/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (99953/1000000)⟩, ⟨168, true, (20213/125000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨578, true, (33731/250000)⟩, ⟨357, true, (94153/500000)⟩, ⟨127, true, (33027/200000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨467, true, (135947/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [93, 59, 17, 84, 85, 7, 41], ⟨167, true, (50603/500000)⟩⟩, ⟨.polynomial 33, [107, 100, 10], ⟨48, true, (32203/100000)⟩⟩, ⟨.polynomial 34, [106, 21, 66], ⟨59, true, (34981/100000)⟩⟩, ⟨.polynomial 35, [105, 102, 4], ⟨18, true, (47957/125000)⟩⟩, ⟨.polynomial 36, [4, 103, 17], ⟨78, true, (311591/1000000)⟩⟩, ⟨.polynomial 37, [101, 93, 31], ⟨235, true, (180719/500000)⟩⟩, ⟨.polynomial 38, [102, 34, 85], ⟨123, true, (360089/1000000)⟩⟩, ⟨.polynomial 39, [103, 34, 13], ⟨239, true, (369917/1000000)⟩⟩]
def state4 : List Endpoint := [⟨239, true, (369917/1000000)⟩, ⟨123, true, (360089/1000000)⟩, ⟨235, true, (180719/500000)⟩, ⟨78, true, (311591/1000000)⟩, ⟨18, true, (47957/125000)⟩, ⟨59, true, (34981/100000)⟩, ⟨48, true, (32203/100000)⟩, ⟨167, true, (50603/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [100, 96, 16], ⟨245, true, (24387/62500)⟩⟩, ⟨.polynomial 41, [11, 27, 73], ⟨259, true, (369917/1000000)⟩⟩, ⟨.polynomial 42, [94, 32, 23], ⟨278, true, (39953/125000)⟩⟩, ⟨.polynomial 43, [29, 47, 68], ⟨278, false, (638237/1000000)⟩⟩, ⟨.polynomial 44, [16, 89, 76], ⟨359, true, (187153/500000)⟩⟩, ⟨.polynomial 45, [28, 90, 70], ⟨389, true, (75089/200000)⟩⟩, ⟨.polynomial 46, [83, 21, 13], ⟨146, true, (330153/1000000)⟩⟩, ⟨.polynomial 47, [84, 29, 77], ⟨148, true, (15757/50000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (15757/50000)⟩, ⟨146, true, (330153/1000000)⟩, ⟨389, true, (75089/200000)⟩, ⟨359, true, (187153/500000)⟩, ⟨278, false, (638237/1000000)⟩, ⟨278, true, (39953/125000)⟩, ⟨259, true, (369917/1000000)⟩, ⟨245, true, (24387/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨148, true, (15757/50000)⟩, ⟨146, true, (330153/1000000)⟩, ⟨389, true, (75089/200000)⟩, ⟨359, true, (187153/500000)⟩, ⟨278, false, (638237/1000000)⟩, ⟨278, true, (39953/125000)⟩, ⟨259, true, (369917/1000000)⟩, ⟨245, true, (24387/62500)⟩, ⟨239, true, (369917/1000000)⟩, ⟨123, true, (360089/1000000)⟩, ⟨235, true, (180719/500000)⟩, ⟨78, true, (311591/1000000)⟩, ⟨18, true, (47957/125000)⟩, ⟨59, true, (34981/100000)⟩, ⟨48, true, (32203/100000)⟩, ⟨168, true, (20213/125000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨578, true, (33731/250000)⟩, ⟨357, true, (94153/500000)⟩, ⟨127, true, (33027/200000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨467, true, (135947/1000000)⟩, ⟨456, true, (6381/31250)⟩, ⟨69, true, (43609/250000)⟩, ⟨346, true, (140129/1000000)⟩, ⟨47, true, (80683/500000)⟩, ⟨378, true, (37889/200000)⟩, ⟨149, true, (1241/12500)⟩, ⟨279, true, (72629/500000)⟩, ⟨79, true, (16381/100000)⟩, ⟨38, true, (53993/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨356, true, (87719/500000)⟩, ⟨126, true, (174089/1000000)⟩, ⟨15, true, (78377/250000)⟩, ⟨13, true, (39369/125000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66718541/125500000)⟩, ⟨289, true, (347/500)⟩, ⟨129, true, (1723073/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (29625778475677/62750000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (2550175497/20000000000)⟩, ⟨16, true, (25790458581/200000000000)⟩, ⟨58, true, (87201004/196878125)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (79467/200000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨29, true, (1723073/15687500)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 33, 34, 35, 39, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 81, 82, 85, 87, 88, 89, 91, 93, 95, 96, 97, 98, 99, 101, 104, 105, 106, 108, 109, 111, 113, 115, 116, 117, 118, 119, 120, 122, 123, 127, 128, 129, 130, 131, 132, 133, 135, 136] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [21, 31, 61], ⟨469, true, (166093/500000)⟩⟩, ⟨.polynomial 49, [15, 60], ⟨248, true, (158779/1000000)⟩⟩, ⟨.polynomial 50, [12, 49], ⟨234, true, (141341/1000000)⟩⟩, ⟨.polynomial 51, [6, 41], ⟨589, true, (146373/1000000)⟩⟩, ⟨.polynomial 52, [4, 40], ⟨489, true, (7771/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 29, 97, 99, 96, 23, 75], ⟨567, true, (26001/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [63, 79, 95, 100, 20, 81, 6], ⟨468, true, (78287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 80, 96, 101, 36, 79, 70], ⟨679, true, (102977/1000000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (102977/1000000)⟩, ⟨468, true, (78287/500000)⟩, ⟨567, true, (26001/250000)⟩, ⟨489, true, (7771/50000)⟩, ⟨589, true, (146373/1000000)⟩, ⟨234, true, (141341/1000000)⟩, ⟨248, true, (158779/1000000)⟩, ⟨469, true, (166093/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [65, 81, 97, 102, 93, 10, 70], ⟨689, true, (178161/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [65, 76, 97, 34, 22, 77, 74], ⟨579, true, (62359/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 76, 98, 101, 109, 89, 43], ⟨267, true, (52213/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 77, 99, 102, 25, 80, 11], ⟨478, true, (78287/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [64, 2, 41, 103, 113, 19, 93], ⟨247, true, (91269/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [65, 3, 42, 104, 105, 35, 12], ⟨467, true, (154301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [65, 29, 100, 103, 116, 23, 98], ⟨236, true, (125987/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [65, 6, 38, 101, 112, 92], ⟨268, true, (23501/200000)⟩⟩]
def state7 : List Endpoint := [⟨268, true, (23501/200000)⟩, ⟨236, true, (125987/1000000)⟩, ⟨467, true, (154301/1000000)⟩, ⟨247, true, (91269/250000)⟩, ⟨478, true, (78287/500000)⟩, ⟨267, true, (52213/500000)⟩, ⟨579, true, (62359/500000)⟩, ⟨689, true, (178161/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [66, 7, 39, 102, 106, 12], ⟨568, true, (195591/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [66, 90, 50, 2, 22, 43, 81], ⟨678, true, (150373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [67, 91, 51, 3, 95, 20, 80], ⟨689, true, (181459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 41, 98, 101, 119, 112, 53], ⟨16, true, (171353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [67, 42, 99, 102, 101, 26], ⟨269, true, (158831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [68, 43, 100, 103, 67, 92], ⟨146, false, (119271/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [69, 44, 101, 104, 67, 90], ⟨469, false, (600909/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [69, 90, 42, 10, 69], ⟨127, false, (418419/1000000)⟩⟩]
def state8 : List Endpoint := [⟨127, false, (418419/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨146, false, (119271/200000)⟩, ⟨269, true, (158831/1000000)⟩, ⟨16, true, (171353/1000000)⟩, ⟨689, true, (181459/500000)⟩, ⟨678, true, (150373/1000000)⟩, ⟨568, true, (195591/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [70, 91, 43, 11, 21, 100], ⟨347, true, (236427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [71, 92, 44, 12, 106, 52], ⟨479, true, (28747/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 25, 5, 108, 110, 101, 28], ⟨368, true, (15371/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 1, 55, 14, 111, 102, 29], ⟨378, true, (210643/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [71, 11, 12, 107, 126, 119, 39], ⟨67, true, (117947/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [33, 11, 13, 18, 125, 58, 114], ⟨69, true, (26919/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [34, 12, 14, 19, 108, 93, 92], ⟨169, true, (127399/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [71, 12, 10, 15, 38, 100, 99], ⟨456, true, (108027/500000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (108027/500000)⟩, ⟨169, true, (127399/1000000)⟩, ⟨69, true, (26919/125000)⟩, ⟨67, true, (117947/1000000)⟩, ⟨378, true, (210643/1000000)⟩, ⟨368, true, (15371/125000)⟩, ⟨479, true, (28747/250000)⟩, ⟨347, true, (236427/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨456, true, (108027/500000)⟩, ⟨169, true, (127399/1000000)⟩, ⟨69, true, (26919/125000)⟩, ⟨67, true, (117947/1000000)⟩, ⟨378, true, (210643/1000000)⟩, ⟨368, true, (15371/125000)⟩, ⟨479, true, (28747/250000)⟩, ⟨347, true, (236427/1000000)⟩, ⟨127, false, (418419/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨146, false, (119271/200000)⟩, ⟨269, true, (158831/1000000)⟩, ⟨16, true, (171353/1000000)⟩, ⟨689, true, (181459/500000)⟩, ⟨678, true, (150373/1000000)⟩, ⟨268, true, (23501/200000)⟩, ⟨236, true, (125987/1000000)⟩, ⟨467, true, (154301/1000000)⟩, ⟨247, true, (91269/250000)⟩, ⟨478, true, (78287/500000)⟩, ⟨267, true, (52213/500000)⟩, ⟨579, true, (62359/500000)⟩, ⟨679, true, (102977/1000000)⟩, ⟨468, true, (78287/500000)⟩, ⟨567, true, (26001/250000)⟩, ⟨489, true, (7771/50000)⟩, ⟨248, true, (158779/1000000)⟩, ⟨146, true, (330153/1000000)⟩, ⟨278, true, (39953/125000)⟩, ⟨245, true, (24387/62500)⟩, ⟨239, true, (369917/1000000)⟩, ⟨18, true, (47957/125000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨578, true, (33731/250000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨47, true, (80683/500000)⟩, ⟨149, true, (1241/12500)⟩, ⟨279, true, (72629/500000)⟩, ⟨79, true, (16381/100000)⟩, ⟨38, true, (53993/500000)⟩, ⟨356, true, (87719/500000)⟩, ⟨126, true, (174089/1000000)⟩, ⟨13, true, (39369/125000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66718541/125500000)⟩, ⟨289, true, (347/500)⟩, ⟨129, true, (1723073/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (29625778475677/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 33, 37, 39, 40, 44, 48, 49, 52, 57, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 118, 119, 123, 124, 126, 127, 129, 131, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [47, 67, 37, 28, 29, 75, 74], ⟨457, true, (124533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 7, 77, 8, 78, 28, 2], ⟨167, true, (65023/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [47, 69, 78, 6, 44, 33, 91], ⟨17, true, (84763/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [48, 70, 79, 7, 42, 60], ⟨78, false, (37417/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [49, 71, 80, 8, 91, 51], ⟨278, false, (600909/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [50, 72, 81, 9, 35, 86], ⟨279, true, (158831/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [16, 4, 23, 79, 103, 102, 101], ⟨27, true, (3339/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [16, 29, 13, 24, 93, 48, 89], ⟨127, true, (222239/1000000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (222239/1000000)⟩, ⟨27, true, (3339/25000)⟩, ⟨279, true, (158831/1000000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨78, false, (37417/62500)⟩, ⟨17, true, (84763/500000)⟩, ⟨167, true, (65023/500000)⟩, ⟨457, true, (124533/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [52, 78, 41, 80, 48, 85, 13], ⟨367, true, (52989/500000)⟩⟩, ⟨.polynomial 53, [12, 31], ⟨89, true, (363887/500000)⟩⟩, ⟨.polynomial 54, [30, 8], ⟨124, true, (370661/500000)⟩⟩, ⟨.polynomial 55, [31, 33], ⟨249, true, (714253/1000000)⟩⟩, ⟨.polynomial 56, [32, 34], ⟨289, true, (714253/1000000)⟩⟩, ⟨.polynomial 57, [105, 15, 47], ⟨39, true, (440011/1000000)⟩⟩, ⟨.polynomial 58, [105, 102, 37], ⟨48, true, (171287/500000)⟩⟩, ⟨.polynomial 59, [50, 53, 21], ⟨49, true, (110041/250000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (110041/250000)⟩, ⟨48, true, (171287/500000)⟩, ⟨39, true, (440011/1000000)⟩, ⟨289, true, (714253/1000000)⟩, ⟨249, true, (714253/1000000)⟩, ⟨124, true, (370661/500000)⟩, ⟨89, true, (363887/500000)⟩, ⟨367, true, (52989/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [73, 104, 29], ⟨69, false, (420577/1000000)⟩⟩, ⟨.polynomial 61, [33, 58, 94], ⟨123, true, (98269/250000)⟩⟩, ⟨.polynomial 62, [34, 38, 9], ⟨237, true, (336391/1000000)⟩⟩, ⟨.polynomial 63, [35, 30, 53], ⟨239, true, (416477/1000000)⟩⟩, ⟨.polynomial 2, [105, 103, 20], ⟨245, true, (201027/500000)⟩⟩, ⟨.polynomial 64, [53, 15, 42], ⟨259, true, (51901/125000)⟩⟩, ⟨.polynomial 65, [42, 37, 36], ⟨278, true, (23269/62500)⟩⟩, ⟨.polynomial 66, [27, 99, 90], ⟨389, true, (396643/1000000)⟩⟩]
def state12 : List Endpoint := [⟨389, true, (396643/1000000)⟩, ⟨278, true, (23269/62500)⟩, ⟨259, true, (51901/125000)⟩, ⟨245, true, (201027/500000)⟩, ⟨239, true, (416477/1000000)⟩, ⟨237, true, (336391/1000000)⟩, ⟨123, true, (98269/250000)⟩, ⟨69, false, (420577/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [97, 43, 94], ⟨148, true, (171287/500000)⟩⟩, ⟨.polynomial 68, [42, 31, 47], ⟨469, true, (186133/500000)⟩⟩, ⟨.polynomial 69, [98, 50, 24], ⟨156, true, (6541/20000)⟩⟩, ⟨.polynomial 70, [51, 48, 49], ⟨569, true, (331699/1000000)⟩⟩, ⟨.polynomial 71, [125, 110, 124, 16, 81], ⟨29, true, (27687/250000)⟩⟩, ⟨.polynomial 72, [11, 55, 116, 18, 77], ⟨234, true, (3169/20000)⟩⟩, ⟨.polynomial 3, [19, 113, 115, 114, 84], ⟨126, true, (90577/500000)⟩⟩, ⟨.polynomial 73, [10, 67, 20, 105, 83], ⟨145, true, (62099/500000)⟩⟩]
def state13 : List Endpoint := [⟨145, true, (62099/500000)⟩, ⟨126, true, (90577/500000)⟩, ⟨234, true, (3169/20000)⟩, ⟨29, true, (27687/250000)⟩, ⟨569, true, (331699/1000000)⟩, ⟨156, true, (6541/20000)⟩, ⟨469, true, (186133/500000)⟩, ⟨148, true, (171287/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨145, true, (62099/500000)⟩, ⟨126, true, (90577/500000)⟩, ⟨234, true, (3169/20000)⟩, ⟨29, true, (27687/250000)⟩, ⟨569, true, (331699/1000000)⟩, ⟨156, true, (6541/20000)⟩, ⟨469, true, (186133/500000)⟩, ⟨148, true, (171287/500000)⟩, ⟨389, true, (396643/1000000)⟩, ⟨278, true, (23269/62500)⟩, ⟨259, true, (51901/125000)⟩, ⟨245, true, (201027/500000)⟩, ⟨239, true, (416477/1000000)⟩, ⟨237, true, (336391/1000000)⟩, ⟨69, false, (420577/1000000)⟩, ⟨49, true, (110041/250000)⟩, ⟨48, true, (171287/500000)⟩, ⟨39, true, (440011/1000000)⟩, ⟨289, true, (714253/1000000)⟩, ⟨249, true, (714253/1000000)⟩, ⟨124, true, (370661/500000)⟩, ⟨89, true, (363887/500000)⟩, ⟨127, true, (222239/1000000)⟩, ⟨27, true, (3339/25000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨78, false, (37417/62500)⟩, ⟨17, true, (84763/500000)⟩, ⟨167, true, (65023/500000)⟩, ⟨457, true, (124533/1000000)⟩, ⟨169, true, (127399/1000000)⟩, ⟨69, true, (26919/125000)⟩, ⟨378, true, (210643/1000000)⟩, ⟨368, true, (15371/125000)⟩, ⟨127, false, (418419/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨146, false, (119271/200000)⟩, ⟨16, true, (171353/1000000)⟩, ⟨689, true, (181459/500000)⟩, ⟨678, true, (150373/1000000)⟩, ⟨236, true, (125987/1000000)⟩, ⟨247, true, (91269/250000)⟩, ⟨267, true, (52213/500000)⟩, ⟨579, true, (62359/500000)⟩, ⟨679, true, (102977/1000000)⟩, ⟨489, true, (7771/50000)⟩, ⟨248, true, (158779/1000000)⟩, ⟨149, true, (1241/12500)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66718541/125500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 33, 34, 36, 37, 40, 41, 42, 44, 45, 46, 48, 50, 52, 53, 54, 57, 58, 68, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 117, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [40, 46, 19, 77, 57], ⟨479, true, (117137/1000000)⟩⟩, ⟨.polynomial 74, [92, 38, 89, 7, 15], ⟨468, true, (162567/1000000)⟩⟩, ⟨.polynomial 75, [42, 76, 11, 79, 35], ⟨478, true, (163893/1000000)⟩⟩, ⟨.polynomial 8, [96, 11, 24, 90, 54], ⟨38, true, (126053/1000000)⟩⟩, ⟨.polynomial 9, [97, 41, 92, 22, 65], ⟨268, true, (60233/500000)⟩⟩, ⟨.polynomial 76, [8, 77, 94, 23, 66], ⟨129, true, (55519/500000)⟩⟩, ⟨.polynomial 12, [23, 77, 27, 86, 55], ⟨79, true, (174337/1000000)⟩⟩, ⟨.polynomial 77, [19, 79, 1, 15, 58], ⟨139, true, (91409/500000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (91409/500000)⟩, ⟨79, true, (174337/1000000)⟩, ⟨129, true, (55519/500000)⟩, ⟨268, true, (60233/500000)⟩, ⟨38, true, (126053/1000000)⟩, ⟨478, true, (163893/1000000)⟩, ⟨468, true, (162567/1000000)⟩, ⟨479, true, (117137/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [20, 79, 26, 88, 57], ⟨279, true, (33761/200000)⟩⟩, ⟨.polynomial 14, [28, 84, 3, 87, 62], ⟨149, true, (101929/1000000)⟩⟩, ⟨.polynomial 78, [97, 40, 18, 104, 22, 98, 61], ⟨36, true, (873/8000)⟩⟩, ⟨.polynomial 19, [22, 4, 89, 34, 30, 101, 64], ⟨47, true, (197797/1000000)⟩⟩, ⟨.polynomial 79, [23, 33, 90, 105, 22, 28, 68], ⟨58, true, (507567/1000000)⟩⟩, ⟨.polynomial 80, [54, 34, 56, 106, 4, 101, 38], ⟨269, true, (171729/1000000)⟩⟩, ⟨.polynomial 81, [96, 102, 19, 10, 95, 1, 76], ⟨356, true, (194323/1000000)⟩⟩, ⟨.polynomial 82, [88, 17, 95, 35, 7, 55, 71], ⟨137, true, (5363/31250)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (5363/31250)⟩, ⟨356, true, (194323/1000000)⟩, ⟨269, true, (171729/1000000)⟩, ⟨58, true, (507567/1000000)⟩, ⟨47, true, (197797/1000000)⟩, ⟨36, true, (873/8000)⟩, ⟨149, true, (101929/1000000)⟩, ⟨279, true, (33761/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [104, 7, 53, 39, 37, 57, 40], ⟨69, true, (233261/1000000)⟩⟩, ⟨.polynomial 23, [28, 98, 102, 101, 103, 99, 77], ⟨456, true, (54821/250000)⟩⟩, ⟨.polynomial 24, [104, 2, 59, 102, 58, 99, 78], ⟨467, true, (159741/1000000)⟩⟩, ⟨.polynomial 25, [91, 8, 40, 100, 108, 51, 81], ⟨369, true, (72753/500000)⟩⟩, ⟨.polynomial 84, [40, 52, 27, 59, 65, 101, 72], ⟨346, true, (89919/500000)⟩⟩, ⟨.polynomial 85, [114, 101, 42, 34, 24, 52, 72], ⟨37, true, (158689/500000)⟩⟩, ⟨.polynomial 27, [114, 99, 112, 106, 0, 22, 89], ⟨357, true, (194893/1000000)⟩⟩, ⟨.polynomial 86, [64, 13, 66, 43, 9, 100, 58], ⟨279, true, (86319/500000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (86319/500000)⟩, ⟨357, true, (194893/1000000)⟩, ⟨37, true, (158689/500000)⟩, ⟨346, true, (89919/500000)⟩, ⟨369, true, (72753/500000)⟩, ⟨467, true, (159741/1000000)⟩, ⟨456, true, (54821/250000)⟩, ⟨69, true, (233261/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [111, 23, 32, 64, 36, 21, 75], ⟨347, true, (255513/1000000)⟩⟩, ⟨.polynomial 88, [121, 29, 40, 110, 28, 7, 81], ⟨56, true, (89997/500000)⟩⟩, ⟨.polynomial 29, [122, 102, 46, 116, 121, 54, 93], ⟨257, true, (70699/500000)⟩⟩, ⟨.polynomial 89, [43, 69, 71, 117, 48, 55, 93], ⟨578, true, (178301/1000000)⟩⟩, ⟨.polynomial 30, [115, 57, 36, 29, 46, 109, 87], ⟨168, true, (319/1600)⟩⟩, ⟨.polynomial 90, [40, 102, 107, 51, 39, 106, 85], ⟨157, true, (22059/200000)⟩⟩, ⟨.polynomial 31, [123, 73, 51, 71, 33, 68, 81], ⟨67, true, (23677/200000)⟩⟩, ⟨.polynomial 91, [42, 68, 109, 26, 41, 29, 87], ⟨568, true, (51253/200000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (51253/200000)⟩, ⟨67, true, (23677/200000)⟩, ⟨157, true, (22059/200000)⟩, ⟨168, true, (319/1600)⟩, ⟨578, true, (178301/1000000)⟩, ⟨257, true, (70699/500000)⟩, ⟨56, true, (89997/500000)⟩, ⟨347, true, (255513/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 92, [52, 75, 109, 18, 72, 61, 66], ⟨127, true, (231017/1000000)⟩⟩, ⟨.polynomial 93, [22, 69, 114], ⟨13, true, (186739/500000)⟩⟩, ⟨.polynomial 94, [23, 17, 14], ⟨39, true, (121973/250000)⟩⟩, ⟨.polynomial 95, [23, 61, 112], ⟨14, true, (460323/1000000)⟩⟩, ⟨.polynomial 33, [127, 124, 34], ⟨48, true, (348567/1000000)⟩⟩, ⟨.polynomial 96, [127, 63, 7], ⟨15, true, (372821/1000000)⟩⟩, ⟨.polynomial 34, [128, 31, 80], ⟨59, true, (78411/200000)⟩⟩, ⟨.polynomial 35, [75, 127, 10], ⟨18, true, (28983/62500)⟩⟩]
def state18 : List Endpoint := [⟨18, true, (28983/62500)⟩, ⟨59, true, (78411/200000)⟩, ⟨15, true, (372821/1000000)⟩, ⟨48, true, (348567/1000000)⟩, ⟨14, true, (460323/1000000)⟩, ⟨39, true, (121973/250000)⟩, ⟨13, true, (186739/500000)⟩, ⟨127, true, (231017/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨18, true, (28983/62500)⟩, ⟨59, true, (78411/200000)⟩, ⟨15, true, (372821/1000000)⟩, ⟨48, true, (348567/1000000)⟩, ⟨14, true, (460323/1000000)⟩, ⟨39, true, (121973/250000)⟩, ⟨13, true, (186739/500000)⟩, ⟨127, true, (231017/1000000)⟩, ⟨568, true, (51253/200000)⟩, ⟨67, true, (23677/200000)⟩, ⟨157, true, (22059/200000)⟩, ⟨168, true, (319/1600)⟩, ⟨578, true, (178301/1000000)⟩, ⟨257, true, (70699/500000)⟩, ⟨56, true, (89997/500000)⟩, ⟨347, true, (255513/1000000)⟩, ⟨279, true, (86319/500000)⟩, ⟨357, true, (194893/1000000)⟩, ⟨346, true, (89919/500000)⟩, ⟨369, true, (72753/500000)⟩, ⟨467, true, (159741/1000000)⟩, ⟨456, true, (54821/250000)⟩, ⟨69, true, (233261/1000000)⟩, ⟨356, true, (194323/1000000)⟩, ⟨269, true, (171729/1000000)⟩, ⟨47, true, (197797/1000000)⟩, ⟨36, true, (873/8000)⟩, ⟨149, true, (101929/1000000)⟩, ⟨79, true, (174337/1000000)⟩, ⟨129, true, (55519/500000)⟩, ⟨268, true, (60233/500000)⟩, ⟨38, true, (126053/1000000)⟩, ⟨478, true, (163893/1000000)⟩, ⟨479, true, (117137/1000000)⟩, ⟨145, true, (62099/500000)⟩, ⟨126, true, (90577/500000)⟩, ⟨569, true, (331699/1000000)⟩, ⟨389, true, (396643/1000000)⟩, ⟨289, true, (714253/1000000)⟩, ⟨249, true, (714253/1000000)⟩, ⟨124, true, (370661/500000)⟩, ⟨89, true, (363887/500000)⟩, ⟨27, true, (3339/25000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨17, true, (84763/500000)⟩, ⟨167, true, (65023/500000)⟩, ⟨457, true, (124533/1000000)⟩, ⟨378, true, (210643/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨16, true, (171353/1000000)⟩, ⟨678, true, (150373/1000000)⟩, ⟨236, true, (125987/1000000)⟩, ⟨267, true, (52213/500000)⟩, ⟨579, true, (62359/500000)⟩, ⟨679, true, (102977/1000000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66718541/125500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 44, 48, 58, 59, 60, 61, 63, 64, 66, 67, 68, 71, 74, 76, 78, 79, 81, 82, 83, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 36, [9, 95, 50], ⟨78, true, (180879/500000)⟩⟩, ⟨.polynomial 38, [52, 36, 89], ⟨123, true, (400141/1000000)⟩⟩, ⟨.polynomial 39, [53, 26, 21], ⟨239, true, (221611/500000)⟩⟩, ⟨.polynomial 40, [96, 95, 24], ⟨245, true, (101321/250000)⟩⟩, ⟨.polynomial 97, [17, 11, 14], ⟨125, true, (48271/100000)⟩⟩, ⟨.polynomial 41, [18, 21, 58], ⟨259, true, (219377/500000)⟩⟩, ⟨.polynomial 42, [58, 36, 56], ⟨278, true, (75053/200000)⟩⟩, ⟨.polynomial 46, [91, 27, 52], ⟨146, true, (382787/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (382787/1000000)⟩, ⟨278, true, (75053/200000)⟩, ⟨259, true, (219377/500000)⟩, ⟨125, true, (48271/100000)⟩, ⟨245, true, (101321/250000)⟩, ⟨239, true, (221611/500000)⟩, ⟨123, true, (400141/1000000)⟩, ⟨78, true, (180879/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [92, 40, 90], ⟨148, true, (349893/1000000)⟩⟩, ⟨.polynomial 48, [29, 42, 63], ⟨469, true, (75971/200000)⟩⟩, ⟨.polynomial 49, [13, 88], ⟨248, true, (171863/1000000)⟩⟩, ⟨.polynomial 52, [2, 66], ⟨489, true, (2157/12500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [89, 30, 110, 38, 109, 29, 58], ⟨567, true, (109037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [89, 101, 62, 39, 16, 103, 4], ⟨468, true, (171487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [90, 102, 63, 40, 42, 101, 95], ⟨679, true, (104461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [91, 103, 64, 41, 56, 52, 95], ⟨689, true, (18639/50000)⟩⟩]
def state20 : List Endpoint := [⟨689, true, (18639/50000)⟩, ⟨679, true, (104461/1000000)⟩, ⟨468, true, (171487/1000000)⟩, ⟨567, true, (109037/1000000)⟩, ⟨489, true, (2157/12500)⟩, ⟨248, true, (171863/1000000)⟩, ⟨469, true, (75971/200000)⟩, ⟨148, true, (349893/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [91, 100, 60, 41, 17, 101, 99], ⟨579, true, (25987/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [90, 27, 61, 114, 120, 13, 57], ⟨247, true, (376583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [91, 28, 62, 115, 119, 110, 53], ⟨267, true, (105421/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [92, 29, 63, 116, 22, 105, 10], ⟨478, true, (42977/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [92, 28, 115, 34, 116, 103, 100], ⟨169, true, (32799/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [92, 4, 49, 118, 119, 42, 11], ⟨467, true, (166779/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [92, 33, 117, 71, 126, 20, 116], ⟨236, true, (65467/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [92, 7, 45, 118, 92], ⟨69, false, (82143/200000)⟩⟩]
def state21 : List Endpoint := [⟨69, false, (82143/200000)⟩, ⟨236, true, (65467/500000)⟩, ⟨467, true, (166779/1000000)⟩, ⟨169, true, (32799/250000)⟩, ⟨478, true, (42977/250000)⟩, ⟨267, true, (105421/1000000)⟩, ⟨247, true, (376583/1000000)⟩, ⟨579, true, (25987/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [93, 8, 46, 119, 124, 62], ⟨268, true, (121681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [93, 113, 60, 2, 18, 72, 107], ⟨678, true, (20633/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [92, 47, 118, 119, 128, 30, 28], ⟨16, true, (189611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [93, 48, 119, 120, 67, 22], ⟨126, true, (91367/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [94, 49, 120, 121, 67, 22], ⟨269, true, (172131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [95, 50, 121, 122, 94, 63], ⟨146, false, (596251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [95, 114, 37, 12, 95], ⟨127, false, (6358/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [96, 115, 38, 13, 70, 58], ⟨479, true, (59789/500000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (59789/500000)⟩, ⟨127, false, (6358/15625)⟩, ⟨146, false, (596251/1000000)⟩, ⟨269, true, (172131/1000000)⟩, ⟨126, true, (91367/500000)⟩, ⟨16, true, (189611/1000000)⟩, ⟨678, true, (20633/125000)⟩, ⟨268, true, (121681/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (59789/500000)⟩, ⟨127, false, (6358/15625)⟩, ⟨146, false, (596251/1000000)⟩, ⟨269, true, (172131/1000000)⟩, ⟨126, true, (91367/500000)⟩, ⟨16, true, (189611/1000000)⟩, ⟨678, true, (20633/125000)⟩, ⟨268, true, (121681/1000000)⟩, ⟨69, false, (82143/200000)⟩, ⟨236, true, (65467/500000)⟩, ⟨467, true, (166779/1000000)⟩, ⟨169, true, (32799/250000)⟩, ⟨478, true, (42977/250000)⟩, ⟨267, true, (105421/1000000)⟩, ⟨247, true, (376583/1000000)⟩, ⟨689, true, (18639/50000)⟩, ⟨679, true, (104461/1000000)⟩, ⟨468, true, (171487/1000000)⟩, ⟨567, true, (109037/1000000)⟩, ⟨489, true, (2157/12500)⟩, ⟨248, true, (171863/1000000)⟩, ⟨469, true, (75971/200000)⟩, ⟨146, true, (382787/1000000)⟩, ⟨278, true, (75053/200000)⟩, ⟨245, true, (101321/250000)⟩, ⟨239, true, (221611/500000)⟩, ⟨78, true, (180879/500000)⟩, ⟨18, true, (28983/62500)⟩, ⟨39, true, (121973/250000)⟩, ⟨13, true, (186739/500000)⟩, ⟨568, true, (51253/200000)⟩, ⟨157, true, (22059/200000)⟩, ⟨168, true, (319/1600)⟩, ⟨578, true, (178301/1000000)⟩, ⟨257, true, (70699/500000)⟩, ⟨347, true, (255513/1000000)⟩, ⟨279, true, (86319/500000)⟩, ⟨369, true, (72753/500000)⟩, ⟨69, true, (233261/1000000)⟩, ⟨356, true, (194323/1000000)⟩, ⟨36, true, (873/8000)⟩, ⟨149, true, (101929/1000000)⟩, ⟨129, true, (55519/500000)⟩, ⟨38, true, (126053/1000000)⟩, ⟨569, true, (331699/1000000)⟩, ⟨389, true, (396643/1000000)⟩, ⟨289, true, (714253/1000000)⟩, ⟨124, true, (370661/500000)⟩, ⟨27, true, (3339/25000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66718541/125500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 31, 32, 37, 38, 40, 42, 43, 44, 45, 47, 48, 51, 54, 55, 58, 59, 61, 63, 68, 69, 70, 72, 74, 75, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [60, 21, 3, 88, 89, 85, 45], ⟨368, true, (125217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 1, 37, 15, 90, 86, 46], ⟨378, true, (223459/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [60, 32, 9, 89, 50, 94, 28], ⟨67, true, (34107/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 18, 6, 10, 27, 84, 83], ⟨456, true, (28227/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [59, 78, 40, 27, 28, 85, 84], ⟨457, true, (63067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 5, 87, 40, 88, 27, 16], ⟨167, true, (2761/20000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [59, 80, 88, 4, 35, 33, 97], ⟨17, true, (190217/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [60, 81, 89, 5, 50, 72], ⟨78, false, (297987/500000)⟩⟩]
def state23 : List Endpoint := [⟨78, false, (297987/500000)⟩, ⟨17, true, (190217/1000000)⟩, ⟨167, true, (2761/20000)⟩, ⟨457, true, (63067/500000)⟩, ⟨456, true, (28227/125000)⟩, ⟨67, true, (34107/250000)⟩, ⟨378, true, (223459/1000000)⟩, ⟨368, true, (125217/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [61, 82, 90, 6, 33, 54], ⟨279, true, (86399/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [11, 3, 19, 88, 107, 106, 105], ⟨27, true, (2126/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [12, 4, 20, 89, 90, 88, 54], ⟨579, true, (13023/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [61, 27, 11, 21, 58, 15, 53], ⟨127, true, (29359/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [64, 89, 45, 43, 51, 95, 11], ⟨367, true, (10911/100000)⟩⟩, ⟨.polynomial 53, [10, 29], ⟨89, true, (747739/1000000)⟩⟩, ⟨.polynomial 54, [27, 8], ⟨124, true, (750321/1000000)⟩⟩, ⟨.polynomial 55, [28, 31], ⟨249, true, (179183/250000)⟩⟩]
def state24 : List Endpoint := [⟨249, true, (179183/250000)⟩, ⟨124, true, (750321/1000000)⟩, ⟨89, true, (747739/1000000)⟩, ⟨367, true, (10911/100000)⟩, ⟨127, true, (29359/125000)⟩, ⟨579, true, (13023/100000)⟩, ⟨27, true, (2126/15625)⟩, ⟨279, true, (86399/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 56, [29, 32], ⟨289, true, (179183/250000)⟩⟩, ⟨.polynomial 98, [57, 14, 4], ⟨37, true, (354663/1000000)⟩⟩, ⟨.polynomial 58, [111, 108, 35], ⟨48, true, (357487/1000000)⟩⟩, ⟨.polynomial 99, [16, 109, 25], ⟨78, true, (98623/250000)⟩⟩, ⟨.polynomial 62, [29, 33, 7], ⟨237, true, (69093/200000)⟩⟩, ⟨.polynomial 63, [30, 24, 58], ⟨239, true, (448571/1000000)⟩⟩, ⟨.polynomial 2, [110, 109, 18], ⟨245, true, (51477/125000)⟩⟩, ⟨.polynomial 100, [57, 11, 54], ⟨125, true, (97313/200000)⟩⟩]
def state25 : List Endpoint := [⟨125, true, (97313/200000)⟩, ⟨245, true, (51477/125000)⟩, ⟨239, true, (448571/1000000)⟩, ⟨237, true, (69093/200000)⟩, ⟨78, true, (98623/250000)⟩, ⟨48, true, (357487/1000000)⟩, ⟨37, true, (354663/1000000)⟩, ⟨289, true, (179183/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 64, [58, 15, 13], ⟨259, true, (222213/500000)⟩⟩, ⟨.polynomial 101, [29, 32, 57], ⟨128, true, (50379/100000)⟩⟩, ⟨.polynomial 65, [39, 33, 32], ⟨278, true, (196083/500000)⟩⟩, ⟨.polynomial 66, [25, 109, 101], ⟨389, true, (409459/1000000)⟩⟩, ⟨.polynomial 102, [107, 38, 22], ⟨146, true, (397829/1000000)⟩⟩, ⟨.polynomial 67, [108, 41, 106], ⟨148, true, (89477/250000)⟩⟩, ⟨.polynomial 68, [40, 30, 46], ⟨469, true, (195409/500000)⟩⟩, ⟨.polynomial 69, [62, 49, 25], ⟨156, true, (178691/500000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (178691/500000)⟩, ⟨469, true, (195409/500000)⟩, ⟨148, true, (89477/250000)⟩, ⟨146, true, (397829/1000000)⟩, ⟨389, true, (409459/1000000)⟩, ⟨278, true, (196083/500000)⟩, ⟨128, true, (50379/100000)⟩, ⟨259, true, (222213/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 70, [50, 21, 48], ⟨569, true, (21483/62500)⟩⟩, ⟨.polynomial 71, [131, 75, 130, 17, 94], ⟨29, true, (111393/1000000)⟩⟩, ⟨.polynomial 3, [19, 121, 122, 10, 96], ⟨126, true, (184653/1000000)⟩⟩, ⟨.polynomial 4, [123, 10, 19, 122, 97], ⟨269, true, (43337/250000)⟩⟩, ⟨.polynomial 73, [13, 77, 21, 116, 96], ⟨145, true, (127503/1000000)⟩⟩, ⟨.polynomial 103, [22, 115, 79, 0, 96], ⟨149, true, (103003/1000000)⟩⟩, ⟨.polynomial 104, [134, 53, 128, 2, 46], ⟨268, true, (61831/500000)⟩⟩, ⟨.polynomial 74, [132, 54, 129, 8, 47], ⟨468, true, (21613/125000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (21613/125000)⟩, ⟨268, true, (61831/500000)⟩, ⟨149, true, (103003/1000000)⟩, ⟨145, true, (127503/1000000)⟩, ⟨269, true, (43337/250000)⟩, ⟨126, true, (184653/1000000)⟩, ⟨29, true, (111393/1000000)⟩, ⟨569, true, (21483/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨468, true, (21613/125000)⟩, ⟨268, true, (61831/500000)⟩, ⟨149, true, (103003/1000000)⟩, ⟨145, true, (127503/1000000)⟩, ⟨126, true, (184653/1000000)⟩, ⟨29, true, (111393/1000000)⟩, ⟨569, true, (21483/62500)⟩, ⟨156, true, (178691/500000)⟩, ⟨148, true, (89477/250000)⟩, ⟨146, true, (397829/1000000)⟩, ⟨389, true, (409459/1000000)⟩, ⟨278, true, (196083/500000)⟩, ⟨128, true, (50379/100000)⟩, ⟨259, true, (222213/500000)⟩, ⟨245, true, (51477/125000)⟩, ⟨239, true, (448571/1000000)⟩, ⟨237, true, (69093/200000)⟩, ⟨78, true, (98623/250000)⟩, ⟨48, true, (357487/1000000)⟩, ⟨37, true, (354663/1000000)⟩, ⟨289, true, (179183/250000)⟩, ⟨249, true, (179183/250000)⟩, ⟨124, true, (750321/1000000)⟩, ⟨89, true, (747739/1000000)⟩, ⟨127, true, (29359/125000)⟩, ⟨579, true, (13023/100000)⟩, ⟨27, true, (2126/15625)⟩, ⟨279, true, (86399/500000)⟩, ⟨78, false, (297987/500000)⟩, ⟨17, true, (190217/1000000)⟩, ⟨457, true, (63067/500000)⟩, ⟨456, true, (28227/125000)⟩, ⟨67, true, (34107/250000)⟩, ⟨378, true, (223459/1000000)⟩, ⟨368, true, (125217/1000000)⟩, ⟨127, false, (6358/15625)⟩, ⟨146, false, (596251/1000000)⟩, ⟨16, true, (189611/1000000)⟩, ⟨678, true, (20633/125000)⟩, ⟨236, true, (65467/500000)⟩, ⟨467, true, (166779/1000000)⟩, ⟨169, true, (32799/250000)⟩, ⟨267, true, (105421/1000000)⟩, ⟨247, true, (376583/1000000)⟩, ⟨689, true, (18639/50000)⟩, ⟨679, true, (104461/1000000)⟩, ⟨489, true, (2157/12500)⟩, ⟨248, true, (171863/1000000)⟩, ⟨39, true, (121973/250000)⟩, ⟨157, true, (22059/200000)⟩, ⟨69, true, (233261/1000000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66718541/125500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 41, 42, 45, 46, 49, 50, 51, 53, 54, 55, 56, 59, 60, 68, 71, 78, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 75, [43, 79, 11, 81, 35], ⟨478, true, (87849/500000)⟩⟩, ⟨.polynomial 105, [44, 79, 28, 82, 36], ⟨479, true, (125561/1000000)⟩⟩, ⟨.polynomial 8, [99, 12, 25, 93, 59], ⟨38, true, (129749/1000000)⟩⟩, ⟨.polynomial 76, [8, 80, 96, 23, 70], ⟨129, true, (55753/500000)⟩⟩, ⟨.polynomial 12, [52, 80, 27, 88, 59], ⟨79, true, (92233/500000)⟩⟩, ⟨.polynomial 13, [20, 81, 25, 89, 60], ⟨279, true, (86983/500000)⟩⟩, ⟨.polynomial 78, [97, 56, 16, 104, 21, 98, 63], ⟨36, true, (11579/100000)⟩⟩, ⟨.polynomial 19, [21, 2, 89, 33, 28, 101, 66], ⟨47, true, (206213/1000000)⟩⟩]
def state28 : List Endpoint := [⟨47, true, (206213/1000000)⟩, ⟨36, true, (11579/100000)⟩, ⟨279, true, (86983/500000)⟩, ⟨79, true, (92233/500000)⟩, ⟨129, true, (55753/500000)⟩, ⟨38, true, (129749/1000000)⟩, ⟨479, true, (125561/1000000)⟩, ⟨478, true, (87849/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 79, [22, 31, 90, 105, 21, 26, 70], ⟨58, true, (272017/500000)⟩⟩, ⟨.polynomial 80, [51, 32, 54, 106, 3, 101, 37], ⟨269, true, (178327/1000000)⟩⟩, ⟨.polynomial 81, [96, 102, 17, 7, 95, 1, 78], ⟨356, true, (205659/1000000)⟩⟩, ⟨.polynomial 83, [103, 5, 55, 37, 34, 53, 62], ⟨69, true, (15157/62500)⟩⟩, ⟨.polynomial 25, [89, 5, 35, 97, 105, 46, 80], ⟨369, true, (150719/1000000)⟩⟩, ⟨.polynomial 84, [35, 47, 21, 52, 60, 98, 71], ⟨346, true, (94571/500000)⟩⟩, ⟨.polynomial 106, [26, 98, 91, 30, 10, 47, 71], ⟨137, true, (23981/125000)⟩⟩, ⟨.polynomial 27, [111, 96, 109, 103, 34, 18, 87], ⟨357, true, (202599/1000000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (202599/1000000)⟩, ⟨137, true, (23981/125000)⟩, ⟨346, true, (94571/500000)⟩, ⟨369, true, (150719/1000000)⟩, ⟨69, true, (15157/62500)⟩, ⟨356, true, (205659/1000000)⟩, ⟨269, true, (178327/1000000)⟩, ⟨58, true, (272017/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 86, [58, 18, 61, 38, 6, 97, 52], ⟨279, true, (177479/1000000)⟩⟩, ⟨.polynomial 87, [108, 15, 27, 60, 32, 16, 74], ⟨347, true, (279163/1000000)⟩⟩, ⟨.polynomial 29, [118, 67, 40, 112, 117, 48, 90], ⟨257, true, (37279/250000)⟩⟩, ⟨.polynomial 89, [37, 44, 65, 113, 42, 49, 90], ⟨578, true, (23661/125000)⟩⟩, ⟨.polynomial 30, [111, 61, 30, 24, 40, 105, 85], ⟨168, true, (12821/62500)⟩⟩, ⟨.polynomial 90, [35, 99, 103, 45, 34, 102, 83], ⟨157, true, (28943/250000)⟩⟩, ⟨.polynomial 91, [36, 66, 104, 23, 35, 22, 84], ⟨568, true, (13797/50000)⟩⟩, ⟨.polynomial 92, [45, 68, 104, 13, 66, 64, 75], ⟨127, true, (60063/250000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (60063/250000)⟩, ⟨568, true, (13797/50000)⟩, ⟨157, true, (28943/250000)⟩, ⟨168, true, (12821/62500)⟩, ⟨578, true, (23661/125000)⟩, ⟨257, true, (37279/250000)⟩, ⟨347, true, (279163/1000000)⟩, ⟨279, true, (177479/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 95, [16, 53, 105], ⟨14, true, (48943/100000)⟩⟩, ⟨.polynomial 33, [120, 117, 25], ⟨48, true, (44863/125000)⟩⟩, ⟨.polynomial 96, [120, 55, 4], ⟨15, true, (398989/1000000)⟩⟩, ⟨.polynomial 35, [64, 119, 6], ⟨18, true, (487747/1000000)⟩⟩, ⟨.polynomial 107, [120, 16, 95], ⟨689, false, (540983/1000000)⟩⟩, ⟨.polynomial 108, [92, 5, 110], ⟨247, false, (543243/1000000)⟩⟩, ⟨.polynomial 97, [11, 6, 8], ⟨125, true, (25257/50000)⟩⟩, ⟨.polynomial 42, [73, 32, 69], ⟨278, true, (394147/1000000)⟩⟩]
def state31 : List Endpoint := [⟨278, true, (394147/1000000)⟩, ⟨125, true, (25257/50000)⟩, ⟨247, false, (543243/1000000)⟩, ⟨689, false, (540983/1000000)⟩, ⟨18, true, (487747/1000000)⟩, ⟨15, true, (398989/1000000)⟩, ⟨48, true, (44863/125000)⟩, ⟨14, true, (48943/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨278, true, (394147/1000000)⟩, ⟨125, true, (25257/50000)⟩, ⟨247, false, (543243/1000000)⟩, ⟨689, false, (540983/1000000)⟩, ⟨18, true, (487747/1000000)⟩, ⟨15, true, (398989/1000000)⟩, ⟨48, true, (44863/125000)⟩, ⟨14, true, (48943/100000)⟩, ⟨127, true, (60063/250000)⟩, ⟨568, true, (13797/50000)⟩, ⟨157, true, (28943/250000)⟩, ⟨168, true, (12821/62500)⟩, ⟨578, true, (23661/125000)⟩, ⟨257, true, (37279/250000)⟩, ⟨347, true, (279163/1000000)⟩, ⟨279, true, (177479/1000000)⟩, ⟨357, true, (202599/1000000)⟩, ⟨137, true, (23981/125000)⟩, ⟨346, true, (94571/500000)⟩, ⟨369, true, (150719/1000000)⟩, ⟨69, true, (15157/62500)⟩, ⟨356, true, (205659/1000000)⟩, ⟨269, true, (178327/1000000)⟩, ⟨47, true, (206213/1000000)⟩, ⟨36, true, (11579/100000)⟩, ⟨79, true, (92233/500000)⟩, ⟨129, true, (55753/500000)⟩, ⟨479, true, (125561/1000000)⟩, ⟨478, true, (87849/500000)⟩, ⟨268, true, (61831/500000)⟩, ⟨149, true, (103003/1000000)⟩, ⟨126, true, (184653/1000000)⟩, ⟨569, true, (21483/62500)⟩, ⟨146, true, (397829/1000000)⟩, ⟨389, true, (409459/1000000)⟩, ⟨245, true, (51477/125000)⟩, ⟨237, true, (69093/200000)⟩, ⟨78, true, (98623/250000)⟩, ⟨124, true, (750321/1000000)⟩, ⟨89, true, (747739/1000000)⟩, ⟨27, true, (2126/15625)⟩, ⟨78, false, (297987/500000)⟩, ⟨17, true, (190217/1000000)⟩, ⟨457, true, (63067/500000)⟩, ⟨456, true, (28227/125000)⟩, ⟨67, true, (34107/250000)⟩, ⟨378, true, (223459/1000000)⟩, ⟨16, true, (189611/1000000)⟩, ⟨467, true, (166779/1000000)⟩, ⟨679, true, (104461/1000000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 38, 41, 42, 46, 48, 49, 54, 55, 58, 60, 61, 62, 63, 64, 65, 69, 72, 77, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 109, [14, 17, 80], ⟨134, true, (564011/1000000)⟩⟩, ⟨.polynomial 47, [81, 29, 79], ⟨148, true, (180849/500000)⟩⟩, ⟨.polynomial 48, [50, 29, 51], ⟨469, true, (396801/1000000)⟩⟩, ⟨.polynomial 49, [9, 77], ⟨248, true, (176959/1000000)⟩⟩, ⟨.polynomial 52, [2, 56], ⟨489, true, (89191/500000)⟩⟩, ⟨.polynomial 110, [10], ⟨13, true, (398989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 24, 99, 30, 98, 22, 49], ⟨567, true, (110417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [79, 91, 54, 31, 13, 93, 5], ⟨468, true, (177609/1000000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (177609/1000000)⟩, ⟨567, true, (110417/1000000)⟩, ⟨13, true, (398989/1000000)⟩, ⟨489, true, (89191/500000)⟩, ⟨248, true, (176959/1000000)⟩, ⟨469, true, (396801/1000000)⟩, ⟨148, true, (180849/500000)⟩, ⟨134, true, (564011/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 92, 55, 32, 45, 54, 86], ⟨678, true, (172963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 93, 56, 33, 34, 92, 86], ⟨679, true, (3309/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 94, 57, 34, 49, 44, 86], ⟨689, true, (38253/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [80, 21, 53, 103, 109, 46, 49], ⟨247, true, (383693/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [81, 22, 54, 104, 108, 99, 43], ⟨267, true, (52957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [82, 23, 55, 105, 106, 57, 46], ⟨467, true, (174233/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [83, 24, 56, 106, 20, 96, 12], ⟨478, true, (88753/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [56, 6, 105, 60, 114, 51, 104], ⟨236, true, (33099/250000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (33099/250000)⟩, ⟨478, true, (88753/500000)⟩, ⟨467, true, (174233/1000000)⟩, ⟨267, true, (52957/500000)⟩, ⟨247, true, (383693/1000000)⟩, ⟨689, true, (38253/100000)⟩, ⟨679, true, (3309/31250)⟩, ⟨678, true, (172963/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [57, 7, 106, 61, 107, 93, 92], ⟨169, true, (67789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [83, 6, 37, 107, 83], ⟨69, false, (80193/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [81, 62, 105, 106, 115, 25, 23], ⟨16, true, (197863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [82, 63, 106, 107, 57, 20], ⟨126, true, (93713/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [82, 100, 28, 8, 82], ⟨127, false, (199901/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [82, 18, 43, 109, 110, 107, 55], ⟨368, true, (126577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [83, 19, 44, 110, 84, 52], ⟨146, false, (297119/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 50, 38, 11, 112, 109, 57], ⟨378, true, (57883/250000)⟩⟩]
def state34 : List Endpoint := [⟨378, true, (57883/250000)⟩, ⟨146, false, (297119/500000)⟩, ⟨368, true, (126577/1000000)⟩, ⟨127, false, (199901/500000)⟩, ⟨126, true, (93713/500000)⟩, ⟨16, true, (197863/1000000)⟩, ⟨69, false, (80193/200000)⟩, ⟨169, true, (67789/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [83, 33, 53, 111, 64, 116, 61], ⟨67, true, (17749/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [81, 14, 47, 54, 60, 107, 106], ⟨456, true, (232141/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [82, 101, 41, 26, 121, 92], ⟨78, false, (297283/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [83, 102, 42, 27, 62, 109, 108], ⟨457, true, (126827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [83, 55, 111, 42, 112, 61, 11], ⟨167, true, (17797/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [83, 104, 112, 5, 23, 33, 120], ⟨17, true, (49403/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 1, 16, 110, 128, 127, 126], ⟨27, true, (34391/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 2, 17, 111, 112, 110, 63], ⟨579, true, (132239/1000000)⟩⟩]
def state35 : List Endpoint := [⟨579, true, (132239/1000000)⟩, ⟨27, true, (34391/250000)⟩, ⟨17, true, (49403/250000)⟩, ⟨167, true, (17797/125000)⟩, ⟨457, true, (126827/1000000)⟩, ⟨78, false, (297283/500000)⟩, ⟨456, true, (232141/1000000)⟩, ⟨67, true, (17749/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨579, true, (132239/1000000)⟩, ⟨27, true, (34391/250000)⟩, ⟨17, true, (49403/250000)⟩, ⟨167, true, (17797/125000)⟩, ⟨457, true, (126827/1000000)⟩, ⟨78, false, (297283/500000)⟩, ⟨456, true, (232141/1000000)⟩, ⟨67, true, (17749/125000)⟩, ⟨378, true, (57883/250000)⟩, ⟨146, false, (297119/500000)⟩, ⟨368, true, (126577/1000000)⟩, ⟨127, false, (199901/500000)⟩, ⟨126, true, (93713/500000)⟩, ⟨16, true, (197863/1000000)⟩, ⟨69, false, (80193/200000)⟩, ⟨169, true, (67789/500000)⟩, ⟨236, true, (33099/250000)⟩, ⟨478, true, (88753/500000)⟩, ⟨467, true, (174233/1000000)⟩, ⟨267, true, (52957/500000)⟩, ⟨247, true, (383693/1000000)⟩, ⟨689, true, (38253/100000)⟩, ⟨679, true, (3309/31250)⟩, ⟨678, true, (172963/1000000)⟩, ⟨468, true, (177609/1000000)⟩, ⟨567, true, (110417/1000000)⟩, ⟨489, true, (89191/500000)⟩, ⟨248, true, (176959/1000000)⟩, ⟨134, true, (564011/1000000)⟩, ⟨247, false, (543243/1000000)⟩, ⟨689, false, (540983/1000000)⟩, ⟨127, true, (60063/250000)⟩, ⟨157, true, (28943/250000)⟩, ⟨168, true, (12821/62500)⟩, ⟨578, true, (23661/125000)⟩, ⟨257, true, (37279/250000)⟩, ⟨279, true, (177479/1000000)⟩, ⟨369, true, (150719/1000000)⟩, ⟨69, true, (15157/62500)⟩, ⟨356, true, (205659/1000000)⟩, ⟨269, true, (178327/1000000)⟩, ⟨47, true, (206213/1000000)⟩, ⟨36, true, (11579/100000)⟩, ⟨129, true, (55753/500000)⟩, ⟨479, true, (125561/1000000)⟩, ⟨268, true, (61831/500000)⟩, ⟨149, true, (103003/1000000)⟩, ⟨89, true, (747739/1000000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 34, 35, 40, 42, 43, 44, 45, 47, 51, 52, 53, 54, 55, 56, 58, 59, 61, 62, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 76, 34, 32, 39, 82, 10], ⟨367, true, (110833/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [31, 74, 23, 24, 39, 48], ⟨79, true, (94023/500000)⟩⟩, ⟨.polynomial 53, [9, 24], ⟨89, true, (75473/100000)⟩⟩, ⟨.polynomial 54, [22, 6], ⟨124, true, (37757/50000)⟩⟩, ⟨.polynomial 55, [23, 26], ⟨249, true, (179663/250000)⟩⟩, ⟨.polynomial 56, [24, 27], ⟨289, true, (179663/250000)⟩⟩, ⟨.polynomial 98, [48, 13, 5], ⟨37, true, (73723/200000)⟩⟩, ⟨.polynomial 58, [98, 95, 31], ⟨48, true, (363609/1000000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (363609/1000000)⟩, ⟨37, true, (73723/200000)⟩, ⟨289, true, (179663/250000)⟩, ⟨249, true, (179663/250000)⟩, ⟨124, true, (37757/50000)⟩, ⟨89, true, (75473/100000)⟩, ⟨79, true, (94023/500000)⟩, ⟨367, true, (110833/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [49, 6, 52], ⟨49, true, (25991/50000)⟩⟩, ⟨.polynomial 99, [16, 97, 32], ⟨78, true, (81591/200000)⟩⟩, ⟨.polynomial 62, [26, 29, 9], ⟨237, true, (349143/1000000)⟩⟩, ⟨.polynomial 63, [27, 51, 48], ⟨239, true, (230721/500000)⟩⟩, ⟨.polynomial 2, [98, 97, 18], ⟨245, true, (418141/1000000)⟩⟩, ⟨.polynomial 64, [48, 49, 13], ⟨259, true, (229417/500000)⟩⟩, ⟨.polynomial 101, [26, 59, 47], ⟨128, true, (8066/15625)⟩⟩, ⟨.polynomial 65, [34, 60, 38], ⟨278, true, (402539/1000000)⟩⟩]
def state37 : List Endpoint := [⟨278, true, (402539/1000000)⟩, ⟨128, true, (8066/15625)⟩, ⟨259, true, (229417/500000)⟩, ⟨245, true, (418141/1000000)⟩, ⟨239, true, (230721/500000)⟩, ⟨237, true, (349143/1000000)⟩, ⟨78, true, (81591/200000)⟩, ⟨49, true, (25991/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 66, [24, 97, 89], ⟨389, true, (104383/250000)⟩⟩, ⟨.polynomial 102, [95, 35, 20], ⟨146, true, (409609/1000000)⟩⟩, ⟨.polynomial 67, [96, 35, 94], ⟨148, true, (181753/500000)⟩⟩, ⟨.polynomial 68, [37, 63, 41], ⟨469, true, (202841/500000)⟩⟩, ⟨.polynomial 69, [52, 45, 23], ⟨156, true, (73713/200000)⟩⟩, ⟨.polynomial 70, [46, 21, 43], ⟨569, true, (5446/15625)⟩⟩, ⟨.polynomial 71, [118, 65, 117, 17, 82], ⟨29, true, (55873/500000)⟩⟩, ⟨.polynomial 111, [19, 42, 109, 54, 52], ⟨126, true, (47089/250000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (47089/250000)⟩, ⟨29, true, (55873/500000)⟩, ⟨569, true, (5446/15625)⟩, ⟨156, true, (73713/200000)⟩, ⟨469, true, (202841/500000)⟩, ⟨148, true, (181753/500000)⟩, ⟨146, true, (409609/1000000)⟩, ⟨389, true, (104383/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 73, [11, 70, 20, 103, 83], ⟨145, true, (64631/500000)⟩⟩, ⟨.polynomial 103, [21, 102, 68, 0, 83], ⟨149, true, (51933/500000)⟩⟩, ⟨.polynomial 104, [120, 47, 114, 66, 40], ⟨268, true, (26017/200000)⟩⟩, ⟨.polynomial 74, [118, 48, 115, 7, 41], ⟨468, true, (91409/500000)⟩⟩, ⟨.polynomial 75, [48, 104, 12, 106, 39], ⟨478, true, (182889/1000000)⟩⟩, ⟨.polynomial 105, [49, 104, 65, 107, 40], ⟨479, true, (130537/1000000)⟩⟩, ⟨.polynomial 8, [123, 13, 27, 117, 84], ⟨38, true, (26297/200000)⟩⟩, ⟨.polynomial 76, [8, 105, 120, 25, 95], ⟨129, true, (55911/500000)⟩⟩]
def state39 : List Endpoint := [⟨129, true, (55911/500000)⟩, ⟨38, true, (26297/200000)⟩, ⟨479, true, (130537/1000000)⟩, ⟨478, true, (182889/1000000)⟩, ⟨468, true, (91409/500000)⟩, ⟨268, true, (26017/200000)⟩, ⟨149, true, (51933/500000)⟩, ⟨145, true, (64631/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 112, [70, 105, 29, 54, 62], ⟨79, true, (37883/200000)⟩⟩, ⟨.polynomial 78, [120, 71, 16, 127, 21, 121, 87], ⟨36, true, (59497/500000)⟩⟩, ⟨.polynomial 19, [21, 1, 113, 35, 29, 124, 90], ⟨47, true, (210933/1000000)⟩⟩, ⟨.polynomial 79, [22, 32, 114, 128, 21, 27, 94], ⟨58, true, (280923/500000)⟩⟩, ⟨.polynomial 80, [55, 33, 58, 129, 72, 124, 41], ⟨269, true, (181423/1000000)⟩⟩, ⟨.polynomial 81, [120, 125, 16, 6, 119, 1, 102], ⟨356, true, (42127/200000)⟩⟩, ⟨.polynomial 83, [126, 74, 59, 39, 35, 57, 86], ⟨69, true, (3876/15625)⟩⟩, ⟨.polynomial 25, [113, 5, 36, 121, 128, 49, 104], ⟨369, true, (76469/500000)⟩⟩]
def state40 : List Endpoint := [⟨369, true, (76469/500000)⟩, ⟨69, true, (3876/15625)⟩, ⟨356, true, (42127/200000)⟩, ⟨269, true, (181423/1000000)⟩, ⟨58, true, (280923/500000)⟩, ⟨47, true, (210933/1000000)⟩, ⟨36, true, (59497/500000)⟩, ⟨79, true, (37883/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨369, true, (76469/500000)⟩, ⟨69, true, (3876/15625)⟩, ⟨356, true, (42127/200000)⟩, ⟨269, true, (181423/1000000)⟩, ⟨47, true, (210933/1000000)⟩, ⟨36, true, (59497/500000)⟩, ⟨79, true, (37883/200000)⟩, ⟨129, true, (55911/500000)⟩, ⟨479, true, (130537/1000000)⟩, ⟨478, true, (182889/1000000)⟩, ⟨468, true, (91409/500000)⟩, ⟨268, true, (26017/200000)⟩, ⟨149, true, (51933/500000)⟩, ⟨145, true, (64631/500000)⟩, ⟨126, true, (47089/250000)⟩, ⟨29, true, (55873/500000)⟩, ⟨569, true, (5446/15625)⟩, ⟨148, true, (181753/500000)⟩, ⟨146, true, (409609/1000000)⟩, ⟨389, true, (104383/250000)⟩, ⟨128, true, (8066/15625)⟩, ⟨259, true, (229417/500000)⟩, ⟨245, true, (418141/1000000)⟩, ⟨239, true, (230721/500000)⟩, ⟨237, true, (349143/1000000)⟩, ⟨78, true, (81591/200000)⟩, ⟨49, true, (25991/50000)⟩, ⟨48, true, (363609/1000000)⟩, ⟨37, true, (73723/200000)⟩, ⟨289, true, (179663/250000)⟩, ⟨124, true, (37757/50000)⟩, ⟨89, true, (75473/100000)⟩, ⟨579, true, (132239/1000000)⟩, ⟨27, true, (34391/250000)⟩, ⟨17, true, (49403/250000)⟩, ⟨457, true, (126827/1000000)⟩, ⟨456, true, (232141/1000000)⟩, ⟨67, true, (17749/125000)⟩, ⟨378, true, (57883/250000)⟩, ⟨146, false, (297119/500000)⟩, ⟨368, true, (126577/1000000)⟩, ⟨16, true, (197863/1000000)⟩, ⟨169, true, (67789/500000)⟩, ⟨236, true, (33099/250000)⟩, ⟨467, true, (174233/1000000)⟩, ⟨267, true, (52957/500000)⟩, ⟨247, true, (383693/1000000)⟩, ⟨689, true, (38253/100000)⟩, ⟨679, true, (3309/31250)⟩, ⟨678, true, (172963/1000000)⟩, ⟨489, true, (89191/500000)⟩, ⟨248, true, (176959/1000000)⟩, ⟨134, true, (564011/1000000)⟩, ⟨127, true, (60063/250000)⟩, ⟨157, true, (28943/250000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 40, 41, 42, 44, 46, 47, 48, 49, 50, 53, 55, 56, 58, 59, 60, 61, 62, 63, 66, 67, 68, 71, 72, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 84, [30, 40, 17, 43, 51, 89, 62], ⟨346, true, (96603/500000)⟩⟩, ⟨.polynomial 106, [21, 89, 82, 25, 8, 39, 62], ⟨137, true, (195449/1000000)⟩⟩, ⟨.polynomial 27, [101, 87, 99, 54, 30, 15, 78], ⟨357, true, (209823/1000000)⟩⟩, ⟨.polynomial 86, [48, 15, 51, 33, 6, 88, 42], ⟨279, true, (36293/200000)⟩⟩, ⟨.polynomial 87, [98, 12, 23, 50, 27, 13, 65], ⟨347, true, (292913/1000000)⟩⟩, ⟨.polynomial 88, [108, 21, 31, 97, 20, 41, 71], ⟨56, true, (195697/1000000)⟩⟩, ⟨.polynomial 29, [109, 60, 36, 103, 108, 41, 82], ⟨257, true, (75913/500000)⟩⟩, ⟨.polynomial 89, [34, 39, 57, 104, 38, 42, 82], ⟨578, true, (96739/500000)⟩⟩]
def state41 : List Endpoint := [⟨578, true, (96739/500000)⟩, ⟨257, true, (75913/500000)⟩, ⟨56, true, (195697/1000000)⟩, ⟨347, true, (292913/1000000)⟩, ⟨279, true, (36293/200000)⟩, ⟨357, true, (209823/1000000)⟩, ⟨137, true, (195449/1000000)⟩, ⟨346, true, (96603/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 30, [102, 50, 27, 22, 37, 97, 77], ⟨168, true, (209947/1000000)⟩⟩, ⟨.polynomial 90, [31, 91, 95, 62, 30, 94, 75], ⟨157, true, (59271/500000)⟩⟩, ⟨.polynomial 91, [32, 57, 96, 21, 31, 20, 76], ⟨568, true, (58399/200000)⟩⟩, ⟨.polynomial 92, [41, 59, 96, 14, 57, 53, 67], ⟨127, true, (7741/31250)⟩⟩, ⟨.polynomial 93, [17, 53, 101], ⟨13, true, (409857/1000000)⟩⟩, ⟨.polynomial 95, [17, 47, 98], ⟨14, true, (100309/200000)⟩⟩, ⟨.polynomial 33, [112, 109, 24], ⟨48, true, (184409/500000)⟩⟩, ⟨.polynomial 96, [112, 49, 5], ⟨15, true, (204577/500000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (204577/500000)⟩, ⟨48, true, (184409/500000)⟩, ⟨14, true, (100309/200000)⟩, ⟨13, true, (409857/1000000)⟩, ⟨127, true, (7741/31250)⟩, ⟨568, true, (58399/200000)⟩, ⟨157, true, (59271/500000)⟩, ⟨168, true, (209947/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 113, [10, 111, 5], ⟨58, true, (145173/250000)⟩⟩, ⟨.polynomial 35, [58, 112, 8], ⟨18, true, (50081/100000)⟩⟩, ⟨.polynomial 107, [113, 19, 89], ⟨689, false, (535431/1000000)⟩⟩, ⟨.polynomial 114, [25, 90, 99], ⟨78, false, (3713/6250)⟩⟩, ⟨.polynomial 108, [87, 8, 105], ⟨247, false, (535783/1000000)⟩⟩, ⟨.polynomial 42, [66, 32, 70], ⟨278, true, (204481/500000)⟩⟩, ⟨.polynomial 109, [17, 20, 107], ⟨134, true, (290681/500000)⟩⟩, ⟨.polynomial 47, [108, 32, 106], ⟨148, true, (368889/1000000)⟩⟩]
def state43 : List Endpoint := [⟨148, true, (368889/1000000)⟩, ⟨134, true, (290681/500000)⟩, ⟨278, true, (204481/500000)⟩, ⟨247, false, (535783/1000000)⟩, ⟨78, false, (3713/6250)⟩, ⟨689, false, (535431/1000000)⟩, ⟨18, true, (50081/100000)⟩, ⟨58, true, (145173/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 48, [68, 32, 72], ⟨469, true, (205329/500000)⟩⟩, ⟨.polynomial 49, [10, 104], ⟨248, true, (22731/125000)⟩⟩, ⟨.polynomial 52, [2, 83], ⟨489, true, (22741/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [105, 26, 125, 32, 124, 24, 62], ⟨567, true, (55743/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [105, 117, 69, 33, 53, 66, 111], ⟨678, true, (5591/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [106, 118, 70, 34, 35, 117, 111], ⟨679, true, (21317/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [107, 119, 71, 35, 61, 49, 111], ⟨689, true, (387567/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [105, 21, 65, 128, 134, 53, 61], ⟨247, true, (193877/500000)⟩⟩]
def state44 : List Endpoint := [⟨247, true, (193877/500000)⟩, ⟨689, true, (387567/1000000)⟩, ⟨679, true, (21317/200000)⟩, ⟨678, true, (5591/31250)⟩, ⟨567, true, (55743/500000)⟩, ⟨489, true, (22741/125000)⟩, ⟨248, true, (22731/125000)⟩, ⟨469, true, (205329/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨247, true, (193877/500000)⟩, ⟨689, true, (387567/1000000)⟩, ⟨679, true, (21317/200000)⟩, ⟨678, true, (5591/31250)⟩, ⟨567, true, (55743/500000)⟩, ⟨489, true, (22741/125000)⟩, ⟨248, true, (22731/125000)⟩, ⟨469, true, (205329/500000)⟩, ⟨148, true, (368889/1000000)⟩, ⟨134, true, (290681/500000)⟩, ⟨278, true, (204481/500000)⟩, ⟨247, false, (535783/1000000)⟩, ⟨78, false, (3713/6250)⟩, ⟨689, false, (535431/1000000)⟩, ⟨18, true, (50081/100000)⟩, ⟨58, true, (145173/250000)⟩, ⟨15, true, (204577/500000)⟩, ⟨48, true, (184409/500000)⟩, ⟨14, true, (100309/200000)⟩, ⟨13, true, (409857/1000000)⟩, ⟨127, true, (7741/31250)⟩, ⟨568, true, (58399/200000)⟩, ⟨157, true, (59271/500000)⟩, ⟨168, true, (209947/1000000)⟩, ⟨578, true, (96739/500000)⟩, ⟨257, true, (75913/500000)⟩, ⟨347, true, (292913/1000000)⟩, ⟨279, true, (36293/200000)⟩, ⟨369, true, (76469/500000)⟩, ⟨69, true, (3876/15625)⟩, ⟨356, true, (42127/200000)⟩, ⟨269, true, (181423/1000000)⟩, ⟨47, true, (210933/1000000)⟩, ⟨36, true, (59497/500000)⟩, ⟨129, true, (55911/500000)⟩, ⟨479, true, (130537/1000000)⟩, ⟨268, true, (26017/200000)⟩, ⟨149, true, (51933/500000)⟩, ⟨126, true, (47089/250000)⟩, ⟨569, true, (5446/15625)⟩, ⟨146, true, (409609/1000000)⟩, ⟨389, true, (104383/250000)⟩, ⟨245, true, (418141/1000000)⟩, ⟨237, true, (349143/1000000)⟩, ⟨78, true, (81591/200000)⟩, ⟨124, true, (37757/50000)⟩, ⟨89, true, (75473/100000)⟩, ⟨27, true, (34391/250000)⟩, ⟨17, true, (49403/250000)⟩, ⟨456, true, (232141/1000000)⟩, ⟨67, true, (17749/125000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 32, 33, 34, 35, 36, 37, 39, 40, 43, 44, 46, 48, 50, 51, 54, 56, 57, 62, 63, 65, 66, 68, 69, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 22, 48, 93, 97, 88, 38], ⟨267, true, (26609/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [71, 23, 49, 94, 95, 50, 41], ⟨467, true, (89637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 5, 93, 52, 102, 45, 92], ⟨236, true, (133097/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [15, 6, 94, 53, 95, 81, 80], ⟨169, true, (8591/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [71, 5, 33, 95, 71], ⟨69, false, (49491/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 54, 93, 94, 103, 23, 21], ⟨16, true, (201189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [69, 87, 26, 6, 69], ⟨127, false, (395741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [18, 5, 6, 96, 52, 27], ⟨126, true, (193009/1000000)⟩⟩]
def state45 : List Endpoint := [⟨126, true, (193009/1000000)⟩, ⟨127, false, (395741/1000000)⟩, ⟨16, true, (201189/1000000)⟩, ⟨69, false, (49491/125000)⟩, ⟨169, true, (8591/62500)⟩, ⟨236, true, (133097/1000000)⟩, ⟨467, true, (89637/500000)⟩, ⟨267, true, (26609/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 15, 39, 97, 98, 95, 49], ⟨368, true, (63717/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [71, 16, 40, 98, 72, 46], ⟨146, false, (591051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 45, 37, 10, 100, 97, 51], ⟨378, true, (23657/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [71, 32, 47, 99, 58, 104, 55], ⟨67, true, (72457/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 13, 43, 48, 54, 95, 94], ⟨456, true, (23677/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [70, 89, 40, 23, 55, 96, 95], ⟨457, true, (63749/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 49, 98, 40, 99, 54, 10], ⟨167, true, (72557/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [70, 91, 99, 4, 34, 29, 107], ⟨17, true, (6287/31250)⟩⟩]
def state46 : List Endpoint := [⟨17, true, (6287/31250)⟩, ⟨167, true, (72557/500000)⟩, ⟨457, true, (63749/500000)⟩, ⟨456, true, (23677/100000)⟩, ⟨67, true, (72457/500000)⟩, ⟨378, true, (23657/100000)⟩, ⟨146, false, (591051/1000000)⟩, ⟨368, true, (63717/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 1, 14, 97, 115, 114, 113], ⟨27, true, (69333/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 2, 15, 98, 99, 97, 56], ⟨579, true, (133209/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [72, 97, 42, 40, 48, 103, 9], ⟨367, true, (2233/20000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [32, 95, 21, 22, 48, 65], ⟨79, true, (96663/500000)⟩⟩, ⟨.polynomial 53, [8, 22], ⟨89, true, (758349/1000000)⟩⟩, ⟨.polynomial 54, [20, 6], ⟨124, true, (474/625)⟩⟩, ⟨.polynomial 55, [21, 24], ⟨249, true, (719871/1000000)⟩⟩, ⟨.polynomial 56, [22, 25], ⟨289, true, (719871/1000000)⟩⟩]
def state47 : List Endpoint := [⟨289, true, (719871/1000000)⟩, ⟨249, true, (719871/1000000)⟩, ⟨124, true, (474/625)⟩, ⟨89, true, (758349/1000000)⟩, ⟨79, true, (96663/500000)⟩, ⟨367, true, (2233/20000)⟩, ⟨579, true, (133209/1000000)⟩, ⟨27, true, (69333/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 98, [57, 12, 5], ⟨37, true, (187779/500000)⟩⟩, ⟨.polynomial 59, [57, 5, 60], ⟨49, true, (133699/250000)⟩⟩, ⟨.polynomial 99, [14, 117, 29], ⟨78, true, (208413/500000)⟩⟩, ⟨.polynomial 115, [94, 7, 103], ⟨78, false, (590169/1000000)⟩⟩, ⟨.polynomial 62, [25, 27, 9], ⟨237, true, (351183/1000000)⟩⟩, ⟨.polynomial 63, [26, 60, 57], ⟨239, true, (233729/500000)⟩⟩, ⟨.polynomial 2, [119, 118, 17], ⟨245, true, (42277/100000)⟩⟩, ⟨.polynomial 116, [94, 120, 23], ⟨146, false, (295243/500000)⟩⟩]
def state48 : List Endpoint := [⟨146, false, (295243/500000)⟩, ⟨245, true, (42277/100000)⟩, ⟨239, true, (233729/500000)⟩, ⟨237, true, (351183/1000000)⟩, ⟨78, false, (590169/1000000)⟩, ⟨78, true, (208413/500000)⟩, ⟨49, true, (133699/250000)⟩, ⟨37, true, (187779/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [57, 59, 14], ⟨259, true, (933/2000)⟩⟩, ⟨.polynomial 101, [25, 69, 56], ⟨128, true, (533041/1000000)⟩⟩, ⟨.polynomial 65, [33, 70, 37], ⟨278, true, (415433/1000000)⟩⟩, ⟨.polynomial 66, [24, 119, 111], ⟨389, true, (42257/100000)⟩⟩, ⟨.polynomial 102, [117, 34, 21], ⟨146, true, (104347/250000)⟩⟩, ⟨.polynomial 68, [35, 72, 39], ⟨469, true, (104099/250000)⟩⟩, ⟨.polynomial 69, [60, 42, 23], ⟨156, true, (187571/500000)⟩⟩, ⟨.polynomial 70, [43, 21, 41], ⟨569, true, (4391/12500)⟩⟩]
def state49 : List Endpoint := [⟨569, true, (4391/12500)⟩, ⟨156, true, (187571/500000)⟩, ⟨469, true, (104099/250000)⟩, ⟨146, true, (104347/250000)⟩, ⟨389, true, (42257/100000)⟩, ⟨278, true, (415433/1000000)⟩, ⟨128, true, (533041/1000000)⟩, ⟨259, true, (933/2000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨569, true, (4391/12500)⟩, ⟨156, true, (187571/500000)⟩, ⟨469, true, (104099/250000)⟩, ⟨146, true, (104347/250000)⟩, ⟨389, true, (42257/100000)⟩, ⟨278, true, (415433/1000000)⟩, ⟨128, true, (533041/1000000)⟩, ⟨259, true, (933/2000)⟩, ⟨146, false, (295243/500000)⟩, ⟨245, true, (42277/100000)⟩, ⟨239, true, (233729/500000)⟩, ⟨237, true, (351183/1000000)⟩, ⟨78, false, (590169/1000000)⟩, ⟨78, true, (208413/500000)⟩, ⟨49, true, (133699/250000)⟩, ⟨37, true, (187779/500000)⟩, ⟨289, true, (719871/1000000)⟩, ⟨249, true, (719871/1000000)⟩, ⟨124, true, (474/625)⟩, ⟨89, true, (758349/1000000)⟩, ⟨579, true, (133209/1000000)⟩, ⟨27, true, (69333/500000)⟩, ⟨17, true, (6287/31250)⟩, ⟨457, true, (63749/500000)⟩, ⟨456, true, (23677/100000)⟩, ⟨67, true, (72457/500000)⟩, ⟨378, true, (23657/100000)⟩, ⟨368, true, (63717/500000)⟩, ⟨127, false, (395741/1000000)⟩, ⟨16, true, (201189/1000000)⟩, ⟨69, false, (49491/125000)⟩, ⟨169, true, (8591/62500)⟩, ⟨236, true, (133097/1000000)⟩, ⟨467, true, (89637/500000)⟩, ⟨267, true, (26609/250000)⟩, ⟨247, true, (193877/500000)⟩, ⟨689, true, (387567/1000000)⟩, ⟨679, true, (21317/200000)⟩, ⟨678, true, (5591/31250)⟩, ⟨489, true, (22741/125000)⟩, ⟨248, true, (22731/125000)⟩, ⟨148, true, (368889/1000000)⟩, ⟨134, true, (290681/500000)⟩, ⟨247, false, (535783/1000000)⟩, ⟨689, false, (535431/1000000)⟩, ⟨58, true, (145173/250000)⟩, ⟨48, true, (184409/500000)⟩, ⟨127, true, (7741/31250)⟩, ⟨157, true, (59271/500000)⟩, ⟨279, true, (36293/200000)⟩, ⟨69, true, (3876/15625)⟩, ⟨269, true, (181423/1000000)⟩, ⟨129, true, (55911/500000)⟩, ⟨149, true, (51933/500000)⟩, ⟨278, false, (600909/1000000)⟩, ⟨469, false, (600909/1000000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 49, 51, 53, 55, 57, 60, 62, 67, 69, 71, 74, 77, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 71, [102, 52, 101, 17, 66], ⟨29, true, (13997/125000)⟩⟩, ⟨.polynomial 111, [19, 35, 93, 48, 44], ⟨126, true, (193657/1000000)⟩⟩, ⟨.polynomial 73, [11, 55, 20, 87, 67], ⟨145, true, (16321/125000)⟩⟩, ⟨.polynomial 103, [21, 86, 55, 0, 67], ⟨149, true, (26117/250000)⟩⟩, ⟨.polynomial 104, [104, 40, 98, 55, 34], ⟨268, true, (2673/20000)⟩⟩, ⟨.polynomial 74, [102, 41, 99, 7, 35], ⟨468, true, (188843/1000000)⟩⟩, ⟨.polynomial 75, [41, 88, 11, 90, 34], ⟨478, true, (151/800)⟩⟩, ⟨.polynomial 105, [42, 88, 56, 91, 35], ⟨479, true, (133767/1000000)⟩⟩]
def state50 : List Endpoint := [⟨479, true, (133767/1000000)⟩, ⟨478, true, (151/800)⟩, ⟨468, true, (188843/1000000)⟩, ⟨268, true, (2673/20000)⟩, ⟨149, true, (26117/250000)⟩, ⟨145, true, (16321/125000)⟩, ⟨126, true, (193657/1000000)⟩, ⟨29, true, (13997/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 8, [107, 12, 27, 101, 68], ⟨38, true, (132489/1000000)⟩⟩, ⟨.polynomial 76, [8, 89, 104, 25, 79], ⟨129, true, (4481/40000)⟩⟩, ⟨.polynomial 112, [60, 89, 29, 47, 54], ⟨79, true, (97023/500000)⟩⟩, ⟨.polynomial 78, [104, 61, 15, 111, 21, 105, 71], ⟨36, true, (30189/250000)⟩⟩, ⟨.polynomial 19, [21, 1, 97, 33, 29, 108, 74], ⟨47, true, (26873/125000)⟩⟩, ⟨.polynomial 80, [47, 32, 50, 112, 62, 107, 25], ⟨269, true, (184851/1000000)⟩⟩, ⟨.polynomial 81, [103, 108, 15, 5, 102, 59, 85], ⟨356, true, (53653/250000)⟩⟩, ⟨.polynomial 83, [109, 64, 51, 36, 34, 49, 69], ⟨69, true, (125921/500000)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (125921/500000)⟩, ⟨356, true, (53653/250000)⟩, ⟨269, true, (184851/1000000)⟩, ⟨47, true, (26873/125000)⟩, ⟨36, true, (30189/250000)⟩, ⟨79, true, (97023/500000)⟩, ⟨129, true, (4481/40000)⟩, ⟨38, true, (132489/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 25, [96, 4, 35, 104, 111, 43, 87], ⟨369, true, (4817/31250)⟩⟩, ⟨.polynomial 84, [35, 44, 58, 49, 57, 105, 78], ⟨346, true, (12263/62500)⟩⟩, ⟨.polynomial 106, [24, 105, 98, 29, 8, 44, 78], ⟨137, true, (9929/50000)⟩⟩, ⟨.polynomial 27, [117, 103, 115, 61, 34, 16, 94], ⟨357, true, (213809/1000000)⟩⟩, ⟨.polynomial 86, [54, 16, 57, 38, 6, 104, 28], ⟨279, true, (92419/500000)⟩⟩, ⟨.polynomial 87, [114, 13, 25, 56, 31, 14, 81], ⟨347, true, (1509/5000)⟩⟩, ⟨.polynomial 88, [124, 22, 36, 113, 21, 46, 87], ⟨56, true, (198809/1000000)⟩⟩, ⟨.polynomial 29, [125, 71, 41, 119, 124, 46, 98], ⟨257, true, (76669/500000)⟩⟩]
def state52 : List Endpoint := [⟨257, true, (76669/500000)⟩, ⟨56, true, (198809/1000000)⟩, ⟨347, true, (1509/5000)⟩, ⟨279, true, (92419/500000)⟩, ⟨357, true, (213809/1000000)⟩, ⟨137, true, (9929/50000)⟩, ⟨346, true, (12263/62500)⟩, ⟨369, true, (4817/31250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 89, [70, 44, 63, 120, 43, 47, 98], ⟨578, true, (98153/500000)⟩⟩, ⟨.polynomial 30, [118, 56, 29, 23, 41, 113, 93], ⟨168, true, (42913/200000)⟩⟩, ⟨.polynomial 90, [35, 107, 111, 73, 33, 110, 91], ⟨157, true, (60319/500000)⟩⟩, ⟨.polynomial 91, [36, 63, 112, 22, 34, 21, 92], ⟨568, true, (301629/1000000)⟩⟩, ⟨.polynomial 92, [46, 65, 112, 14, 63, 59, 83], ⟨127, true, (10073/40000)⟩⟩, ⟨.polynomial 93, [17, 58, 117], ⟨13, true, (82989/200000)⟩⟩, ⟨.polynomial 95, [17, 52, 114], ⟨14, true, (31823/62500)⟩⟩, ⟨.polynomial 33, [128, 125, 25], ⟨48, true, (374843/1000000)⟩⟩]
def state53 : List Endpoint := [⟨48, true, (374843/1000000)⟩, ⟨14, true, (31823/62500)⟩, ⟨13, true, (82989/200000)⟩, ⟨127, true, (10073/40000)⟩, ⟨568, true, (301629/1000000)⟩, ⟨157, true, (60319/500000)⟩, ⟨168, true, (42913/200000)⟩, ⟨578, true, (98153/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨48, true, (374843/1000000)⟩, ⟨14, true, (31823/62500)⟩, ⟨13, true, (82989/200000)⟩, ⟨127, true, (10073/40000)⟩, ⟨568, true, (301629/1000000)⟩, ⟨157, true, (60319/500000)⟩, ⟨168, true, (42913/200000)⟩, ⟨578, true, (98153/500000)⟩, ⟨257, true, (76669/500000)⟩, ⟨56, true, (198809/1000000)⟩, ⟨347, true, (1509/5000)⟩, ⟨279, true, (92419/500000)⟩, ⟨357, true, (213809/1000000)⟩, ⟨137, true, (9929/50000)⟩, ⟨346, true, (12263/62500)⟩, ⟨369, true, (4817/31250)⟩, ⟨69, true, (125921/500000)⟩, ⟨356, true, (53653/250000)⟩, ⟨269, true, (184851/1000000)⟩, ⟨47, true, (26873/125000)⟩, ⟨36, true, (30189/250000)⟩, ⟨79, true, (97023/500000)⟩, ⟨129, true, (4481/40000)⟩, ⟨479, true, (133767/1000000)⟩, ⟨478, true, (151/800)⟩, ⟨268, true, (2673/20000)⟩, ⟨149, true, (26117/250000)⟩, ⟨126, true, (193657/1000000)⟩, ⟨569, true, (4391/12500)⟩, ⟨146, true, (104347/250000)⟩, ⟨389, true, (42257/100000)⟩, ⟨245, true, (42277/100000)⟩, ⟨237, true, (351183/1000000)⟩, ⟨78, true, (208413/500000)⟩, ⟨124, true, (474/625)⟩, ⟨89, true, (758349/1000000)⟩, ⟨27, true, (69333/500000)⟩, ⟨17, true, (6287/31250)⟩, ⟨457, true, (63749/500000)⟩, ⟨456, true, (23677/100000)⟩, ⟨67, true, (72457/500000)⟩, ⟨378, true, (23657/100000)⟩, ⟨16, true, (201189/1000000)⟩, ⟨467, true, (89637/500000)⟩, ⟨267, true, (26609/250000)⟩, ⟨679, true, (21317/200000)⟩, ⟨678, true, (5591/31250)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 35, 36, 41, 43, 45, 50, 51, 53, 54, 55, 56, 57, 58, 61, 65, 66, 69, 70, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 96, [87, 37, 5], ⟨15, true, (207411/500000)⟩⟩, ⟨.polynomial 113, [10, 86, 5], ⟨58, true, (296719/500000)⟩⟩, ⟨.polynomial 35, [44, 87, 8], ⟨18, true, (254377/500000)⟩⟩, ⟨.polynomial 107, [88, 19, 64], ⟨689, false, (531653/1000000)⟩⟩, ⟨.polynomial 114, [25, 65, 74], ⟨78, false, (589449/1000000)⟩⟩, ⟨.polynomial 108, [62, 8, 80], ⟨247, false, (53167/100000)⟩⟩, ⟨.polynomial 117, [89, 62, 24], ⟨469, false, (149661/250000)⟩⟩, ⟨.polynomial 42, [51, 32, 53], ⟨278, true, (209499/500000)⟩⟩]
def state54 : List Endpoint := [⟨278, true, (209499/500000)⟩, ⟨469, false, (149661/250000)⟩, ⟨247, false, (53167/100000)⟩, ⟨78, false, (589449/1000000)⟩, ⟨689, false, (531653/1000000)⟩, ⟨18, true, (254377/500000)⟩, ⟨58, true, (296719/500000)⟩, ⟨15, true, (207411/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 43, [19, 59, 78], ⟨278, false, (598657/1000000)⟩⟩, ⟨.polynomial 109, [19, 22, 84], ⟨134, true, (29669/50000)⟩⟩, ⟨.polynomial 47, [85, 34, 83], ⟨148, true, (1499/4000)⟩⟩, ⟨.polynomial 48, [54, 34, 56], ⟨469, true, (209813/500000)⟩⟩, ⟨.polynomial 49, [12, 81], ⟨248, true, (92409/500000)⟩⟩, ⟨.polynomial 52, [2, 60], ⟨489, true, (184819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [82, 28, 102, 34, 101, 26, 52], ⟨567, true, (112121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 94, 57, 35, 48, 56, 88], ⟨678, true, (45599/250000)⟩⟩]
def state55 : List Endpoint := [⟨678, true, (45599/250000)⟩, ⟨567, true, (112121/1000000)⟩, ⟨489, true, (184819/1000000)⟩, ⟨248, true, (92409/500000)⟩, ⟨469, true, (209813/500000)⟩, ⟨148, true, (1499/4000)⟩, ⟨134, true, (29669/50000)⟩, ⟨278, false, (598657/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [83, 95, 58, 36, 37, 94, 88], ⟨679, true, (53619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [84, 96, 59, 37, 52, 47, 88], ⟨689, true, (390311/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [82, 23, 55, 105, 111, 49, 52], ⟨247, true, (195189/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [83, 24, 56, 106, 110, 101, 46], ⟨267, true, (107183/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [84, 25, 57, 107, 108, 59, 49], ⟨467, true, (36507/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [16, 5, 106, 61, 115, 53, 105], ⟨236, true, (66867/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [17, 6, 107, 62, 108, 94, 93], ⟨169, true, (138727/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [84, 5, 39, 108, 84], ⟨69, false, (12287/31250)⟩⟩]
def state56 : List Endpoint := [⟨69, false, (12287/31250)⟩, ⟨169, true, (138727/1000000)⟩, ⟨236, true, (66867/500000)⟩, ⟨467, true, (36507/200000)⟩, ⟨267, true, (107183/1000000)⟩, ⟨247, true, (195189/500000)⟩, ⟨689, true, (390311/1000000)⟩, ⟨679, true, (53619/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [82, 63, 106, 107, 116, 25, 23], ⟨16, true, (203173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [82, 100, 28, 6, 82], ⟨127, false, (393117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [83, 101, 29, 7, 83], ⟨147, false, (58573/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [21, 6, 7, 110, 61, 30], ⟨126, true, (9847/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [22, 7, 8, 111, 85, 1], ⟨146, false, (293731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [85, 17, 47, 112, 113, 110, 59], ⟨368, true, (3999/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 53, 41, 11, 114, 111, 60], ⟨378, true, (47957/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [85, 35, 56, 113, 67, 118, 64], ⟨67, true, (146861/1000000)⟩⟩]
def state57 : List Endpoint := [⟨67, true, (146861/1000000)⟩, ⟨378, true, (47957/200000)⟩, ⟨368, true, (3999/31250)⟩, ⟨146, false, (293731/500000)⟩, ⟨126, true, (9847/50000)⟩, ⟨147, false, (58573/250000)⟩, ⟨127, false, (393117/1000000)⟩, ⟨16, true, (203173/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 14, 50, 57, 63, 109, 108], ⟨456, true, (239849/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [84, 103, 44, 25, 64, 110, 109], ⟨457, true, (12799/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [84, 57, 112, 44, 113, 63, 11], ⟨167, true, (73479/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [84, 105, 113, 4, 37, 32, 121], ⟨17, true, (20313/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 1, 15, 111, 129, 128, 127], ⟨27, true, (139529/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 2, 16, 112, 113, 111, 65], ⟨579, true, (133887/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [86, 111, 45, 43, 55, 117, 8], ⟨367, true, (56139/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [35, 109, 22, 23, 55, 74], ⟨79, true, (197017/1000000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (197017/1000000)⟩, ⟨367, true, (56139/500000)⟩, ⟨579, true, (133887/1000000)⟩, ⟨27, true, (139529/1000000)⟩, ⟨17, true, (20313/100000)⟩, ⟨167, true, (73479/500000)⟩, ⟨457, true, (12799/100000)⟩, ⟨456, true, (239849/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨79, true, (197017/1000000)⟩, ⟨367, true, (56139/500000)⟩, ⟨579, true, (133887/1000000)⟩, ⟨27, true, (139529/1000000)⟩, ⟨17, true, (20313/100000)⟩, ⟨167, true, (73479/500000)⟩, ⟨457, true, (12799/100000)⟩, ⟨456, true, (239849/1000000)⟩, ⟨67, true, (146861/1000000)⟩, ⟨378, true, (47957/200000)⟩, ⟨368, true, (3999/31250)⟩, ⟨126, true, (9847/50000)⟩, ⟨127, false, (393117/1000000)⟩, ⟨16, true, (203173/1000000)⟩, ⟨69, false, (12287/31250)⟩, ⟨169, true, (138727/1000000)⟩, ⟨236, true, (66867/500000)⟩, ⟨467, true, (36507/200000)⟩, ⟨267, true, (107183/1000000)⟩, ⟨247, true, (195189/500000)⟩, ⟨689, true, (390311/1000000)⟩, ⟨679, true, (53619/500000)⟩, ⟨678, true, (45599/250000)⟩, ⟨567, true, (112121/1000000)⟩, ⟨489, true, (184819/1000000)⟩, ⟨248, true, (92409/500000)⟩, ⟨148, true, (1499/4000)⟩, ⟨134, true, (29669/50000)⟩, ⟨278, false, (598657/1000000)⟩, ⟨469, false, (149661/250000)⟩, ⟨247, false, (53167/100000)⟩, ⟨689, false, (531653/1000000)⟩, ⟨58, true, (296719/500000)⟩, ⟨48, true, (374843/1000000)⟩, ⟨127, true, (10073/40000)⟩, ⟨157, true, (60319/500000)⟩, ⟨168, true, (42913/200000)⟩, ⟨257, true, (76669/500000)⟩, ⟨279, true, (92419/500000)⟩, ⟨369, true, (4817/31250)⟩, ⟨69, true, (125921/500000)⟩, ⟨269, true, (184851/1000000)⟩, ⟨47, true, (26873/125000)⟩, ⟨36, true, (30189/250000)⟩, ⟨129, true, (4481/40000)⟩, ⟨479, true, (133767/1000000)⟩, ⟨268, true, (2673/20000)⟩, ⟨149, true, (26117/250000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 38, 40, 43, 45, 46, 48, 51, 55, 56, 58, 59, 60, 62, 63, 65, 66, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 53, [8, 21], ⟨89, true, (760949/1000000)⟩⟩, ⟨.polynomial 54, [19, 6], ⟨124, true, (760991/1000000)⟩⟩, ⟨.polynomial 55, [20, 23], ⟨249, true, (721271/1000000)⟩⟩, ⟨.polynomial 56, [21, 24], ⟨289, true, (721271/1000000)⟩⟩, ⟨.polynomial 98, [47, 12, 5], ⟨37, true, (75979/200000)⟩⟩, ⟨.polynomial 59, [47, 5, 50], ⟨49, true, (68221/125000)⟩⟩, ⟨.polynomial 99, [14, 92, 28], ⟨78, true, (422257/1000000)⟩⟩, ⟨.polynomial 115, [69, 7, 78], ⟨78, false, (293239/500000)⟩⟩]
def state59 : List Endpoint := [⟨78, false, (293239/500000)⟩, ⟨78, true, (422257/1000000)⟩, ⟨49, true, (68221/125000)⟩, ⟨37, true, (75979/200000)⟩, ⟨289, true, (721271/1000000)⟩, ⟨249, true, (721271/1000000)⟩, ⟨124, true, (760991/1000000)⟩, ⟨89, true, (760949/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 62, [24, 26, 9], ⟨237, true, (70639/200000)⟩⟩, ⟨.polynomial 63, [25, 50, 48], ⟨239, true, (472729/1000000)⟩⟩, ⟨.polynomial 2, [94, 93, 17], ⟨245, true, (425849/1000000)⟩⟩, ⟨.polynomial 116, [69, 95, 22], ⟨146, false, (117311/200000)⟩⟩, ⟨.polynomial 64, [49, 50, 14], ⟨259, true, (472063/1000000)⟩⟩, ⟨.polynomial 101, [24, 59, 49], ⟨128, true, (109031/200000)⟩⟩, ⟨.polynomial 65, [32, 60, 36], ⟨278, true, (423229/1000000)⟩⟩, ⟨.polynomial 66, [24, 94, 86], ⟨389, true, (85157/200000)⟩⟩]
def state60 : List Endpoint := [⟨389, true, (85157/200000)⟩, ⟨278, true, (423229/1000000)⟩, ⟨128, true, (109031/200000)⟩, ⟨259, true, (472063/1000000)⟩, ⟨146, false, (117311/200000)⟩, ⟨245, true, (425849/1000000)⟩, ⟨239, true, (472729/1000000)⟩, ⟨237, true, (70639/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 102, [92, 33, 21], ⟨146, true, (422493/1000000)⟩⟩, ⟨.polynomial 68, [34, 62, 38], ⟨469, true, (21177/50000)⟩⟩, ⟨.polynomial 69, [53, 41, 23], ⟨156, true, (379717/1000000)⟩⟩, ⟨.polynomial 70, [42, 21, 40], ⟨569, true, (176623/500000)⟩⟩, ⟨.polynomial 71, [114, 64, 113, 17, 78], ⟨29, true, (112189/1000000)⟩⟩, ⟨.polynomial 111, [19, 39, 105, 55, 51], ⟨126, true, (98731/500000)⟩⟩, ⟨.polynomial 73, [11, 69, 20, 99, 79], ⟨145, true, (263/2000)⟩⟩, ⟨.polynomial 103, [21, 98, 67, 0, 79], ⟨149, true, (26231/250000)⟩⟩]
def state61 : List Endpoint := [⟨149, true, (26231/250000)⟩, ⟨145, true, (263/2000)⟩, ⟨126, true, (98731/500000)⟩, ⟨29, true, (112189/1000000)⟩, ⟨569, true, (176623/500000)⟩, ⟨156, true, (379717/1000000)⟩, ⟨469, true, (21177/50000)⟩, ⟨146, true, (422493/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 104, [116, 44, 110, 65, 38], ⟨268, true, (136043/1000000)⟩⟩, ⟨.polynomial 74, [114, 45, 111, 7, 39], ⟨468, true, (77/400)⟩⟩, ⟨.polynomial 75, [45, 100, 11, 102, 38], ⟨478, true, (7699/40000)⟩⟩, ⟨.polynomial 105, [46, 100, 65, 103, 39], ⟨479, true, (136079/1000000)⟩⟩, ⟨.polynomial 8, [119, 12, 27, 113, 80], ⟨38, true, (133161/1000000)⟩⟩, ⟨.polynomial 76, [8, 101, 116, 25, 91], ⟨129, true, (112241/1000000)⟩⟩, ⟨.polynomial 112, [70, 101, 29, 51, 61], ⟨79, true, (98771/500000)⟩⟩, ⟨.polynomial 78, [116, 71, 15, 123, 21, 117, 83], ⟨36, true, (61029/500000)⟩⟩]
def state62 : List Endpoint := [⟨36, true, (61029/500000)⟩, ⟨79, true, (98771/500000)⟩, ⟨129, true, (112241/1000000)⟩, ⟨38, true, (133161/1000000)⟩, ⟨479, true, (136079/1000000)⟩, ⟨478, true, (7699/40000)⟩, ⟨468, true, (77/400)⟩, ⟨268, true, (136043/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 19, [21, 1, 109, 35, 29, 120, 86], ⟨47, true, (109017/500000)⟩⟩, ⟨.polynomial 80, [51, 32, 54, 124, 71, 119, 25], ⟨269, true, (18811/100000)⟩⟩, ⟨.polynomial 81, [115, 120, 15, 5, 114, 66, 97], ⟨356, true, (21733/100000)⟩⟩, ⟨.polynomial 83, [121, 73, 55, 38, 34, 53, 63], ⟨69, true, (255923/1000000)⟩⟩, ⟨.polynomial 25, [108, 4, 35, 116, 123, 46, 99], ⟨369, true, (155013/1000000)⟩⟩, ⟨.polynomial 84, [35, 47, 63, 53, 62, 117, 90], ⟨346, true, (99329/500000)⟩⟩, ⟨.polynomial 106, [24, 117, 110, 29, 8, 47, 90], ⟨137, true, (12561/62500)⟩⟩, ⟨.polynomial 27, [129, 115, 127, 66, 34, 16, 106], ⟨357, true, (54129/250000)⟩⟩]
def state63 : List Endpoint := [⟨357, true, (54129/250000)⟩, ⟨137, true, (12561/62500)⟩, ⟨346, true, (99329/500000)⟩, ⟨369, true, (155013/1000000)⟩, ⟨69, true, (255923/1000000)⟩, ⟨356, true, (21733/100000)⟩, ⟨269, true, (18811/100000)⟩, ⟨47, true, (109017/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨357, true, (54129/250000)⟩, ⟨137, true, (12561/62500)⟩, ⟨346, true, (99329/500000)⟩, ⟨369, true, (155013/1000000)⟩, ⟨69, true, (255923/1000000)⟩, ⟨356, true, (21733/100000)⟩, ⟨269, true, (18811/100000)⟩, ⟨47, true, (109017/500000)⟩, ⟨36, true, (61029/500000)⟩, ⟨79, true, (98771/500000)⟩, ⟨129, true, (112241/1000000)⟩, ⟨479, true, (136079/1000000)⟩, ⟨478, true, (7699/40000)⟩, ⟨468, true, (77/400)⟩, ⟨268, true, (136043/1000000)⟩, ⟨149, true, (26231/250000)⟩, ⟨126, true, (98731/500000)⟩, ⟨29, true, (112189/1000000)⟩, ⟨569, true, (176623/500000)⟩, ⟨146, true, (422493/1000000)⟩, ⟨389, true, (85157/200000)⟩, ⟨259, true, (472063/1000000)⟩, ⟨146, false, (117311/200000)⟩, ⟨245, true, (425849/1000000)⟩, ⟨239, true, (472729/1000000)⟩, ⟨237, true, (70639/200000)⟩, ⟨78, true, (422257/1000000)⟩, ⟨49, true, (68221/125000)⟩, ⟨289, true, (721271/1000000)⟩, ⟨124, true, (760991/1000000)⟩, ⟨89, true, (760949/1000000)⟩, ⟨579, true, (133887/1000000)⟩, ⟨27, true, (139529/1000000)⟩, ⟨17, true, (20313/100000)⟩, ⟨457, true, (12799/100000)⟩, ⟨456, true, (239849/1000000)⟩, ⟨67, true, (146861/1000000)⟩, ⟨378, true, (47957/200000)⟩, ⟨16, true, (203173/1000000)⟩, ⟨169, true, (138727/1000000)⟩, ⟨467, true, (36507/200000)⟩, ⟨267, true, (107183/1000000)⟩, ⟨247, true, (195189/500000)⟩, ⟨689, true, (390311/1000000)⟩, ⟨679, true, (53619/500000)⟩, ⟨678, true, (45599/250000)⟩, ⟨489, true, (184819/1000000)⟩, ⟨469, false, (149661/250000)⟩, ⟨48, true, (374843/1000000)⟩, ⟨127, true, (10073/40000)⟩, ⟨157, true, (60319/500000)⟩, ⟨189, false, (32534384524323/62750000000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨24, false, (26033875101243/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 27, 28, 29, 30, 31, 33, 34, 36, 38, 39, 42, 43, 44, 46, 47, 48, 49, 53, 55, 57, 58, 59, 60, 61, 62, 64, 69, 73, 74, 75, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 86, [41, 15, 44, 29, 6, 79, 22], ⟨279, true, (5879/31250)⟩⟩, ⟨.polynomial 87, [89, 12, 21, 43, 25, 13, 56], ⟨347, true, (153943/500000)⟩⟩, ⟨.polynomial 88, [99, 20, 29, 88, 19, 37, 62], ⟨56, true, (201051/1000000)⟩⟩, ⟨.polynomial 29, [100, 53, 32, 94, 99, 37, 73], ⟨257, true, (30899/200000)⟩⟩, ⟨.polynomial 89, [52, 35, 50, 95, 34, 38, 73], ⟨578, true, (49689/250000)⟩⟩, ⟨.polynomial 30, [93, 44, 25, 21, 33, 88, 68], ⟨168, true, (217873/1000000)⟩⟩, ⟨.polynomial 90, [29, 82, 86, 55, 27, 85, 66], ⟨157, true, (15249/125000)⟩⟩, ⟨.polynomial 91, [30, 50, 87, 21, 28, 20, 67], ⟨568, true, (153873/500000)⟩⟩]
def state64 : List Endpoint := [⟨568, true, (153873/500000)⟩, ⟨157, true, (15249/125000)⟩, ⟨168, true, (217873/1000000)⟩, ⟨578, true, (49689/250000)⟩, ⟨257, true, (30899/200000)⟩, ⟨56, true, (201051/1000000)⟩, ⟨347, true, (153943/500000)⟩, ⟨279, true, (5879/31250)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 92, [37, 52, 87, 14, 50, 47, 55], ⟨127, true, (256007/1000000)⟩⟩, ⟨.polynomial 93, [17, 47, 92], ⟨13, true, (418231/1000000)⟩⟩, ⟨.polynomial 95, [17, 43, 89], ⟨14, true, (128541/250000)⟩⟩, ⟨.polynomial 33, [103, 100, 24], ⟨48, true, (757/2000)⟩⟩, ⟨.polynomial 96, [103, 45, 5], ⟨15, true, (209061/500000)⟩⟩, ⟨.polynomial 113, [10, 102, 5], ⟨58, true, (601797/1000000)⟩⟩, ⟨.polynomial 35, [52, 103, 8], ⟨18, true, (257023/500000)⟩⟩, ⟨.polynomial 107, [104, 19, 80], ⟨689, false, (131893/250000)⟩⟩]
def state65 : List Endpoint := [⟨689, false, (131893/250000)⟩, ⟨18, true, (257023/500000)⟩, ⟨58, true, (601797/1000000)⟩, ⟨15, true, (209061/500000)⟩, ⟨48, true, (757/2000)⟩, ⟨14, true, (128541/250000)⟩, ⟨13, true, (418231/1000000)⟩, ⟨127, true, (256007/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 114, [25, 81, 90], ⟨78, false, (585953/1000000)⟩⟩, ⟨.polynomial 108, [78, 8, 96], ⟨247, false, (8242/15625)⟩⟩, ⟨.polynomial 117, [105, 78, 24], ⟨469, false, (119077/200000)⟩⟩, ⟨.polynomial 42, [60, 33, 64], ⟨278, true, (212811/500000)⟩⟩, ⟨.polynomial 109, [18, 21, 99], ⟨134, true, (300931/500000)⟩⟩, ⟨.polynomial 47, [100, 33, 98], ⟨148, true, (15139/40000)⟩⟩, ⟨.polynomial 48, [62, 33, 66], ⟨469, true, (106463/250000)⟩⟩, ⟨.polynomial 49, [11, 96], ⟨248, true, (186621/1000000)⟩⟩]
def state66 : List Endpoint := [⟨248, true, (186621/1000000)⟩, ⟨469, true, (106463/250000)⟩, ⟨148, true, (15139/40000)⟩, ⟨134, true, (300931/500000)⟩, ⟨278, true, (212811/500000)⟩, ⟨469, false, (119077/200000)⟩, ⟨247, false, (8242/15625)⟩, ⟨78, false, (585953/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 52, [2, 75], ⟨489, true, (5833/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [97, 27, 117, 33, 116, 25, 59], ⟨567, true, (112563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [97, 109, 64, 34, 52, 63, 103], ⟨678, true, (92291/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [98, 110, 65, 35, 36, 109, 103], ⟨679, true, (107731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [99, 111, 66, 36, 58, 48, 103], ⟨689, true, (196049/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [97, 22, 62, 120, 126, 52, 58], ⟨247, true, (196057/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [98, 23, 63, 121, 125, 116, 46], ⟨267, true, (107719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [99, 24, 64, 122, 123, 66, 50], ⟨467, true, (92313/500000)⟩⟩]
def state67 : List Endpoint := [⟨467, true, (92313/500000)⟩, ⟨267, true, (107719/1000000)⟩, ⟨247, true, (196057/500000)⟩, ⟨689, true, (196049/500000)⟩, ⟨679, true, (107731/1000000)⟩, ⟨678, true, (92291/500000)⟩, ⟨567, true, (112563/1000000)⟩, ⟨489, true, (5833/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨467, true, (92313/500000)⟩, ⟨267, true, (107719/1000000)⟩, ⟨247, true, (196057/500000)⟩, ⟨689, true, (196049/500000)⟩, ⟨679, true, (107731/1000000)⟩, ⟨678, true, (92291/500000)⟩, ⟨567, true, (112563/1000000)⟩, ⟨489, true, (5833/31250)⟩, ⟨248, true, (186621/1000000)⟩, ⟨469, true, (106463/250000)⟩, ⟨148, true, (15139/40000)⟩, ⟨134, true, (300931/500000)⟩, ⟨278, true, (212811/500000)⟩, ⟨469, false, (119077/200000)⟩, ⟨247, false, (8242/15625)⟩, ⟨78, false, (585953/1000000)⟩, ⟨689, false, (131893/250000)⟩, ⟨18, true, (257023/500000)⟩, ⟨58, true, (601797/1000000)⟩, ⟨15, true, (209061/500000)⟩, ⟨48, true, (757/2000)⟩, ⟨14, true, (128541/250000)⟩, ⟨13, true, (418231/1000000)⟩, ⟨127, true, (256007/1000000)⟩, ⟨568, true, (153873/500000)⟩, ⟨157, true, (15249/125000)⟩, ⟨578, true, (49689/250000)⟩, ⟨257, true, (30899/200000)⟩, ⟨347, true, (153943/500000)⟩, ⟨279, true, (5879/31250)⟩, ⟨369, true, (155013/1000000)⟩, ⟨69, true, (255923/1000000)⟩, ⟨356, true, (21733/100000)⟩, ⟨269, true, (18811/100000)⟩, ⟨36, true, (61029/500000)⟩, ⟨129, true, (112241/1000000)⟩, ⟨479, true, (136079/1000000)⟩, ⟨268, true, (136043/1000000)⟩, ⟨149, true, (26231/250000)⟩, ⟨569, true, (176623/500000)⟩, ⟨146, true, (422493/1000000)⟩, ⟨389, true, (85157/200000)⟩, ⟨245, true, (425849/1000000)⟩, ⟨237, true, (70639/200000)⟩, ⟨78, true, (422257/1000000)⟩, ⟨124, true, (760991/1000000)⟩, ⟨89, true, (760949/1000000)⟩, ⟨27, true, (139529/1000000)⟩, ⟨456, true, (239849/1000000)⟩, ⟨67, true, (146861/1000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 35, 36, 37, 38, 40, 42, 43, 46, 47, 50, 51, 52, 55, 57, 58, 61, 62, 64, 67, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [15, 5, 86, 49, 95, 43, 85], ⟨236, true, (134297/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [16, 6, 87, 50, 88, 74, 73], ⟨169, true, (69809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [65, 5, 33, 88, 65], ⟨69, false, (391397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [63, 51, 86, 87, 96, 24, 22], ⟨16, true, (51103/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [63, 80, 27, 6, 63], ⟨127, false, (391381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [64, 81, 28, 7, 64], ⟨147, false, (114187/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [20, 6, 7, 90, 51, 29], ⟨126, true, (100269/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [21, 7, 8, 91, 66, 1], ⟨146, false, (145809/250000)⟩⟩]
def state68 : List Endpoint := [⟨146, false, (145809/250000)⟩, ⟨126, true, (100269/500000)⟩, ⟨147, false, (114187/500000)⟩, ⟨127, false, (391381/1000000)⟩, ⟨16, true, (51103/250000)⟩, ⟨69, false, (391397/1000000)⟩, ⟨169, true, (69809/500000)⟩, ⟨236, true, (134297/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [66, 17, 41, 92, 93, 90, 49], ⟨368, true, (12831/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 45, 38, 11, 94, 91, 50], ⟨378, true, (60469/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [66, 34, 47, 93, 57, 98, 54], ⟨67, true, (2963/20000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [64, 14, 44, 48, 64], ⟨268, false, (296287/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [65, 15, 45, 49, 54, 90, 89], ⟨456, true, (241899/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [66, 84, 42, 25, 55, 91, 90], ⟨457, true, (32079/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 50, 93, 42, 94, 54, 12], ⟨167, true, (74109/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [66, 86, 94, 5, 37, 32, 102], ⟨17, true, (20441/100000)⟩⟩]
def state69 : List Endpoint := [⟨17, true, (20441/100000)⟩, ⟨167, true, (74109/500000)⟩, ⟨457, true, (32079/250000)⟩, ⟨456, true, (241899/1000000)⟩, ⟨268, false, (296287/1000000)⟩, ⟨67, true, (2963/20000)⟩, ⟨378, true, (60469/250000)⟩, ⟨368, true, (12831/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [8, 1, 16, 92, 110, 109, 108], ⟨27, true, (35067/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 2, 17, 93, 94, 92, 56], ⟨579, true, (134497/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [68, 92, 44, 43, 50, 98, 9], ⟨367, true, (112703/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [35, 90, 23, 24, 50, 65], ⟨79, true, (401/2000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [36, 91, 24, 25, 8, 73], ⟨278, false, (119047/200000)⟩⟩, ⟨.polynomial 53, [10, 25], ⟨89, true, (762731/1000000)⟩⟩, ⟨.polynomial 54, [23, 7], ⟨124, true, (762787/1000000)⟩⟩, ⟨.polynomial 55, [24, 27], ⟨249, true, (7223/10000)⟩⟩]
def state70 : List Endpoint := [⟨249, true, (7223/10000)⟩, ⟨124, true, (762787/1000000)⟩, ⟨89, true, (762731/1000000)⟩, ⟨278, false, (119047/200000)⟩, ⟨79, true, (401/2000)⟩, ⟨367, true, (112703/1000000)⟩, ⟨579, true, (134497/1000000)⟩, ⟨27, true, (35067/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 56, [25, 28], ⟨289, true, (7223/10000)⟩⟩, ⟨.polynomial 98, [59, 14, 6], ⟨37, true, (382911/1000000)⟩⟩, ⟨.polynomial 99, [15, 112, 31], ⟨78, true, (106433/250000)⟩⟩, ⟨.polynomial 115, [90, 7, 98], ⟨78, false, (116599/200000)⟩⟩, ⟨.polynomial 62, [27, 29, 9], ⟨237, true, (354719/1000000)⟩⟩, ⟨.polynomial 63, [28, 62, 59], ⟨239, true, (23871/50000)⟩⟩, ⟨.polynomial 2, [114, 113, 17], ⟨245, true, (427899/1000000)⟩⟩, ⟨.polynomial 116, [90, 115, 24], ⟨146, false, (582957/1000000)⟩⟩]
def state71 : List Endpoint := [⟨146, false, (582957/1000000)⟩, ⟨245, true, (427899/1000000)⟩, ⟨239, true, (23871/50000)⟩, ⟨237, true, (354719/1000000)⟩, ⟨78, false, (116599/200000)⟩, ⟨78, true, (106433/250000)⟩, ⟨37, true, (382911/1000000)⟩, ⟨289, true, (7223/10000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 64, [59, 61, 14], ⟨259, true, (1491/3125)⟩⟩, ⟨.polynomial 65, [34, 70, 38], ⟨278, true, (53543/125000)⟩⟩, ⟨.polynomial 66, [24, 113, 105], ⟨389, true, (106969/250000)⟩⟩, ⟨.polynomial 102, [111, 35, 20], ⟨146, true, (106461/250000)⟩⟩, ⟨.polynomial 68, [36, 72, 40], ⟨469, true, (107109/250000)⟩⟩, ⟨.polynomial 69, [62, 43, 22], ⟨156, true, (382773/1000000)⟩⟩, ⟨.polynomial 70, [44, 20, 42], ⟨569, true, (354791/1000000)⟩⟩, ⟨.polynomial 71, [133, 74, 132, 15, 98], ⟨29, true, (112367/1000000)⟩⟩]
def state72 : List Endpoint := [⟨29, true, (112367/1000000)⟩, ⟨569, true, (354791/1000000)⟩, ⟨156, true, (382773/1000000)⟩, ⟨469, true, (107109/250000)⟩, ⟨146, true, (106461/250000)⟩, ⟨389, true, (106969/250000)⟩, ⟨278, true, (53543/125000)⟩, ⟨259, true, (1491/3125)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨29, true, (112367/1000000)⟩, ⟨569, true, (354791/1000000)⟩, ⟨156, true, (382773/1000000)⟩, ⟨469, true, (107109/250000)⟩, ⟨146, true, (106461/250000)⟩, ⟨389, true, (106969/250000)⟩, ⟨278, true, (53543/125000)⟩, ⟨259, true, (1491/3125)⟩, ⟨146, false, (582957/1000000)⟩, ⟨245, true, (427899/1000000)⟩, ⟨239, true, (23871/50000)⟩, ⟨237, true, (354719/1000000)⟩, ⟨78, false, (116599/200000)⟩, ⟨78, true, (106433/250000)⟩, ⟨37, true, (382911/1000000)⟩, ⟨289, true, (7223/10000)⟩, ⟨249, true, (7223/10000)⟩, ⟨124, true, (762787/1000000)⟩, ⟨89, true, (762731/1000000)⟩, ⟨278, false, (119047/200000)⟩, ⟨579, true, (134497/1000000)⟩, ⟨27, true, (35067/250000)⟩, ⟨17, true, (20441/100000)⟩, ⟨457, true, (32079/250000)⟩, ⟨456, true, (241899/1000000)⟩, ⟨67, true, (2963/20000)⟩, ⟨378, true, (60469/250000)⟩, ⟨368, true, (12831/100000)⟩, ⟨127, false, (391381/1000000)⟩, ⟨16, true, (51103/250000)⟩, ⟨69, false, (391397/1000000)⟩, ⟨169, true, (69809/500000)⟩, ⟨236, true, (134297/1000000)⟩, ⟨467, true, (92313/500000)⟩, ⟨267, true, (107719/1000000)⟩, ⟨247, true, (196057/500000)⟩, ⟨689, true, (196049/500000)⟩, ⟨679, true, (107731/1000000)⟩, ⟨678, true, (92291/500000)⟩, ⟨489, true, (5833/31250)⟩, ⟨248, true, (186621/1000000)⟩, ⟨148, true, (15139/40000)⟩, ⟨134, true, (300931/500000)⟩, ⟨469, false, (119077/200000)⟩, ⟨247, false, (8242/15625)⟩, ⟨689, false, (131893/250000)⟩, ⟨58, true, (601797/1000000)⟩, ⟨48, true, (757/2000)⟩, ⟨127, true, (256007/1000000)⟩, ⟨157, true, (15249/125000)⟩, ⟨279, true, (5879/31250)⟩, ⟨69, true, (255923/1000000)⟩, ⟨269, true, (18811/100000)⟩, ⟨129, true, (112241/1000000)⟩, ⟨149, true, (26231/250000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (5222755171/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (5222755171/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (311257/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (311257/500000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 53, 54, 56, 58, 60, 63, 65, 69, 71, 73, 75, 78, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 111, [17, 34, 89, 48, 44], ⟨126, true, (40181/200000)⟩⟩, ⟨.polynomial 73, [10, 55, 18, 83, 64], ⟨145, true, (66079/500000)⟩⟩, ⟨.polynomial 103, [19, 82, 55, 0, 64], ⟨149, true, (21051/200000)⟩⟩, ⟨.polynomial 104, [100, 39, 94, 55, 33], ⟨268, true, (137863/1000000)⟩⟩, ⟨.polynomial 74, [98, 40, 95, 7, 34], ⟨468, true, (194967/1000000)⟩⟩, ⟨.polynomial 75, [40, 84, 11, 86, 33], ⟨478, true, (194957/1000000)⟩⟩, ⟨.polynomial 105, [41, 84, 56, 87, 34], ⟨479, true, (137877/1000000)⟩⟩, ⟨.polynomial 8, [103, 12, 25, 97, 65], ⟨38, true, (16701/125000)⟩⟩]
def state73 : List Endpoint := [⟨38, true, (16701/125000)⟩, ⟨479, true, (137877/1000000)⟩, ⟨478, true, (194957/1000000)⟩, ⟨468, true, (194967/1000000)⟩, ⟨268, true, (137863/1000000)⟩, ⟨149, true, (21051/200000)⟩, ⟨145, true, (66079/500000)⟩, ⟨126, true, (40181/200000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 76, [8, 85, 100, 23, 76], ⟨129, true, (112407/1000000)⟩⟩, ⟨.polynomial 112, [60, 85, 27, 46, 54], ⟨79, true, (6277/31250)⟩⟩, ⟨.polynomial 78, [100, 61, 15, 107, 20, 101, 68], ⟨36, true, (12321/100000)⟩⟩, ⟨.polynomial 19, [20, 1, 93, 32, 27, 104, 71], ⟨47, true, (110339/500000)⟩⟩, ⟨.polynomial 80, [46, 30, 49, 108, 62, 103, 24], ⟨269, true, (190879/1000000)⟩⟩, ⟨.polynomial 81, [99, 104, 15, 5, 98, 59, 82], ⟨356, true, (21913/100000)⟩⟩, ⟨.polynomial 83, [105, 64, 50, 35, 32, 48, 33], ⟨69, true, (129911/500000)⟩⟩, ⟨.polynomial 25, [92, 4, 33, 100, 107, 42, 84], ⟨369, true, (77851/500000)⟩⟩]
def state74 : List Endpoint := [⟨369, true, (77851/500000)⟩, ⟨69, true, (129911/500000)⟩, ⟨356, true, (21913/100000)⟩, ⟨269, true, (190879/1000000)⟩, ⟨47, true, (110339/500000)⟩, ⟨36, true, (12321/100000)⟩, ⟨79, true, (6277/31250)⟩, ⟨129, true, (112407/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 84, [33, 43, 57, 48, 56, 101, 75], ⟨346, true, (200311/1000000)⟩⟩, ⟨.polynomial 27, [112, 98, 110, 59, 31, 15, 90], ⟨357, true, (8737/40000)⟩⟩, ⟨.polynomial 86, [52, 15, 55, 35, 5, 99, 26], ⟨279, true, (11929/62500)⟩⟩, ⟨.polynomial 87, [109, 12, 24, 54, 29, 13, 77], ⟨347, true, (156119/500000)⟩⟩, ⟨.polynomial 29, [119, 69, 37, 113, 118, 43, 93], ⟨257, true, (155259/1000000)⟩⟩, ⟨.polynomial 89, [68, 41, 60, 114, 39, 44, 93], ⟨578, true, (200407/1000000)⟩⟩, ⟨.polynomial 30, [112, 53, 27, 21, 37, 107, 88], ⟨168, true, (44123/200000)⟩⟩, ⟨.polynomial 90, [32, 101, 105, 71, 30, 104, 86], ⟨157, true, (12319/100000)⟩⟩]
def state75 : List Endpoint := [⟨157, true, (12319/100000)⟩, ⟨168, true, (44123/200000)⟩, ⟨578, true, (200407/1000000)⟩, ⟨257, true, (155259/1000000)⟩, ⟨347, true, (156119/500000)⟩, ⟨279, true, (11929/62500)⟩, ⟨357, true, (8737/40000)⟩, ⟨346, true, (200311/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨157, true, (12319/100000)⟩, ⟨168, true, (44123/200000)⟩, ⟨578, true, (200407/1000000)⟩, ⟨257, true, (155259/1000000)⟩, ⟨347, true, (156119/500000)⟩, ⟨279, true, (11929/62500)⟩, ⟨357, true, (8737/40000)⟩, ⟨346, true, (200311/1000000)⟩, ⟨369, true, (77851/500000)⟩, ⟨69, true, (129911/500000)⟩, ⟨356, true, (21913/100000)⟩, ⟨269, true, (190879/1000000)⟩, ⟨47, true, (110339/500000)⟩, ⟨36, true, (12321/100000)⟩, ⟨79, true, (6277/31250)⟩, ⟨129, true, (112407/1000000)⟩, ⟨479, true, (137877/1000000)⟩, ⟨468, true, (194967/1000000)⟩, ⟨268, true, (137863/1000000)⟩, ⟨149, true, (21051/200000)⟩, ⟨126, true, (40181/200000)⟩, ⟨569, true, (354791/1000000)⟩, ⟨146, true, (106461/250000)⟩, ⟨389, true, (106969/250000)⟩, ⟨259, true, (1491/3125)⟩, ⟨245, true, (427899/1000000)⟩, ⟨237, true, (354719/1000000)⟩, ⟨78, true, (106433/250000)⟩, ⟨124, true, (762787/1000000)⟩, ⟨89, true, (762731/1000000)⟩, ⟨27, true, (35067/250000)⟩, ⟨17, true, (20441/100000)⟩, ⟨457, true, (32079/250000)⟩, ⟨456, true, (241899/1000000)⟩, ⟨67, true, (2963/20000)⟩, ⟨378, true, (60469/250000)⟩, ⟨16, true, (51103/250000)⟩, ⟨169, true, (69809/500000)⟩, ⟨467, true, (92313/500000)⟩, ⟨267, true, (107719/1000000)⟩, ⟨247, true, (196057/500000)⟩, ⟨689, true, (196049/500000)⟩, ⟨679, true, (107731/1000000)⟩, ⟨678, true, (92291/500000)⟩, ⟨469, false, (119077/200000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (7818060614837/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (50744314147/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 25, 28, 29, 31, 33, 35, 37, 41, 42, 45, 46, 47, 48, 49, 50, 53, 55, 57, 58, 59, 60, 61, 62, 67, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 91, [25, 41, 68, 18, 24, 17, 51], ⟨568, true, (156089/500000)⟩⟩, ⟨.polynomial 92, [29, 43, 68, 12, 41, 38, 45], ⟨127, true, (259787/1000000)⟩⟩, ⟨.polynomial 93, [15, 38, 73], ⟨13, true, (210311/500000)⟩⟩, ⟨.polynomial 95, [15, 34, 70], ⟨14, true, (64761/125000)⟩⟩, ⟨.polynomial 96, [82, 35, 4], ⟨15, true, (2103/5000)⟩⟩, ⟨.polynomial 35, [41, 81, 6], ⟨18, true, (518027/1000000)⟩⟩, ⟨.polynomial 107, [82, 15, 62], ⟨689, false, (523673/1000000)⟩⟩, ⟨.polynomial 114, [21, 63, 69], ⟨78, false, (582631/1000000)⟩⟩]
def state76 : List Endpoint := [⟨78, false, (582631/1000000)⟩, ⟨689, false, (523673/1000000)⟩, ⟨18, true, (518027/1000000)⟩, ⟨15, true, (2103/5000)⟩, ⟨14, true, (64761/125000)⟩, ⟨13, true, (210311/500000)⟩, ⟨127, true, (259787/1000000)⟩, ⟨568, true, (156089/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 108, [60, 6, 75], ⟨247, false, (130927/250000)⟩⟩, ⟨.polynomial 118, [49, 60, 14], ⟨479, false, (293517/1000000)⟩⟩, ⟨.polynomial 42, [49, 28, 53], ⟨278, true, (107541/250000)⟩⟩, ⟨.polynomial 48, [49, 27, 53], ⟨469, true, (215117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 19, 91, 25, 90, 18, 44], ⟨567, true, (28221/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 84, 49, 26, 40, 48, 78], ⟨678, true, (37199/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 85, 50, 27, 28, 84, 78], ⟨679, true, (108199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [75, 86, 51, 28, 44, 38, 78], ⟨689, true, (393273/1000000)⟩⟩]
def state77 : List Endpoint := [⟨689, true, (393273/1000000)⟩, ⟨679, true, (108199/1000000)⟩, ⟨678, true, (37199/200000)⟩, ⟨567, true, (28221/250000)⟩, ⟨469, true, (215117/500000)⟩, ⟨278, true, (107541/250000)⟩, ⟨479, false, (293517/1000000)⟩, ⟨247, false, (130927/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 16, 47, 94, 99, 41, 44], ⟨247, true, (393287/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 17, 48, 95, 98, 90, 37], ⟨267, true, (21641/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [76, 18, 49, 96, 97, 51, 40], ⟨467, true, (93009/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 95, 53, 103, 45, 94], ⟨236, true, (5391/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [12, 6, 96, 54, 97, 84, 83], ⟨169, true, (28059/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [77, 5, 30, 97, 77], ⟨68, false, (1117/5000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [78, 6, 31, 98, 78], ⟨69, false, (195111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [76, 56, 96, 97, 105, 19, 18], ⟨16, true, (205367/1000000)⟩⟩]
def state78 : List Endpoint := [⟨16, true, (205367/1000000)⟩, ⟨69, false, (195111/500000)⟩, ⟨68, false, (1117/5000)⟩, ⟨169, true, (28059/200000)⟩, ⟨236, true, (5391/40000)⟩, ⟨467, true, (93009/500000)⟩, ⟨267, true, (21641/200000)⟩, ⟨247, true, (393287/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [76, 91, 22, 7, 76], ⟨127, false, (6097/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [77, 92, 23, 8, 77], ⟨147, false, (223421/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [17, 7, 8, 100, 78, 0], ⟨146, false, (579427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [18, 8, 9, 101, 78, 17], ⟨469, false, (295937/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [79, 16, 39, 102, 103, 100, 51], ⟨368, true, (128531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [80, 45, 34, 12, 104, 101, 52], ⟨378, true, (12163/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [79, 29, 48, 103, 60, 108, 57], ⟨67, true, (149083/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [79, 15, 42, 49, 79], ⟨268, false, (292343/1000000)⟩⟩]
def state79 : List Endpoint := [⟨268, false, (292343/1000000)⟩, ⟨67, true, (149083/1000000)⟩, ⟨378, true, (12163/50000)⟩, ⟨368, true, (128531/1000000)⟩, ⟨469, false, (295937/500000)⟩, ⟨146, false, (579427/1000000)⟩, ⟨147, false, (223421/1000000)⟩, ⟨127, false, (6097/15625)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨268, false, (292343/1000000)⟩, ⟨67, true, (149083/1000000)⟩, ⟨378, true, (12163/50000)⟩, ⟨368, true, (128531/1000000)⟩, ⟨469, false, (295937/500000)⟩, ⟨146, false, (579427/1000000)⟩, ⟨127, false, (6097/15625)⟩, ⟨16, true, (205367/1000000)⟩, ⟨69, false, (195111/500000)⟩, ⟨68, false, (1117/5000)⟩, ⟨169, true, (28059/200000)⟩, ⟨236, true, (5391/40000)⟩, ⟨467, true, (93009/500000)⟩, ⟨267, true, (21641/200000)⟩, ⟨247, true, (393287/1000000)⟩, ⟨689, true, (393273/1000000)⟩, ⟨679, true, (108199/1000000)⟩, ⟨678, true, (37199/200000)⟩, ⟨567, true, (28221/250000)⟩, ⟨278, true, (107541/250000)⟩, ⟨247, false, (130927/250000)⟩, ⟨689, false, (523673/1000000)⟩, ⟨18, true, (518027/1000000)⟩, ⟨13, true, (210311/500000)⟩, ⟨127, true, (259787/1000000)⟩, ⟨157, true, (12319/100000)⟩, ⟨578, true, (200407/1000000)⟩, ⟨257, true, (155259/1000000)⟩, ⟨347, true, (156119/500000)⟩, ⟨279, true, (11929/62500)⟩, ⟨369, true, (77851/500000)⟩, ⟨69, true, (129911/500000)⟩, ⟨356, true, (21913/100000)⟩, ⟨269, true, (190879/1000000)⟩, ⟨129, true, (112407/1000000)⟩, ⟨479, true, (137877/1000000)⟩, ⟨268, true, (137863/1000000)⟩, ⟨149, true, (21051/200000)⟩, ⟨569, true, (354791/1000000)⟩, ⟨146, true, (106461/250000)⟩, ⟨245, true, (427899/1000000)⟩, ⟨158, false, (25372511109/31500500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 29, 30, 32, 34, 35, 36, 37, 40, 41, 42, 43, 47, 48, 50, 51, 53, 54, 57, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [44, 15, 33, 36, 40, 63, 62], ⟨456, true, (48653/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [45, 57, 30, 20, 41, 64, 63], ⟨457, true, (64267/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 37, 66, 30, 67, 41, 12], ⟨167, true, (149109/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [45, 59, 67, 5, 26, 25, 74], ⟨17, true, (102681/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [9, 1, 16, 65, 81, 80, 79], ⟨27, true, (28173/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 2, 17, 66, 67, 65, 43], ⟨579, true, (67509/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [47, 65, 32, 31, 38, 71, 9], ⟨367, true, (112997/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [28, 63, 23, 24, 16, 58], ⟨78, false, (579413/1000000)⟩⟩]
def state80 : List Endpoint := [⟨78, false, (579413/1000000)⟩, ⟨367, true, (112997/1000000)⟩, ⟨579, true, (67509/500000)⟩, ⟨27, true, (28173/200000)⟩, ⟨17, true, (102681/500000)⟩, ⟨167, true, (149109/1000000)⟩, ⟨457, true, (64267/500000)⟩, ⟨456, true, (48653/200000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [29, 64, 24, 25, 8, 52], ⟨278, false, (591657/1000000)⟩⟩, ⟨.polynomial 53, [10, 25], ⟨89, true, (191033/250000)⟩⟩, ⟨.polynomial 54, [23, 7], ⟨124, true, (191041/250000)⟩⟩, ⟨.polynomial 55, [24, 27], ⟨249, true, (361627/500000)⟩⟩, ⟨.polynomial 56, [25, 28], ⟨289, true, (361627/500000)⟩⟩, ⟨.polynomial 99, [14, 83, 30], ⟨78, true, (214039/500000)⟩⟩, ⟨.polynomial 62, [25, 27, 7], ⟨237, true, (355977/1000000)⟩⟩, ⟨.polynomial 63, [26, 48, 45], ⟨239, true, (120339/250000)⟩⟩]
def state81 : List Endpoint := [⟨239, true, (120339/250000)⟩, ⟨237, true, (355977/1000000)⟩, ⟨78, true, (214039/500000)⟩, ⟨289, true, (361627/500000)⟩, ⟨249, true, (361627/500000)⟩, ⟨124, true, (191041/250000)⟩, ⟨89, true, (191033/250000)⟩, ⟨278, false, (591657/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 2, [84, 83, 15], ⟨245, true, (85853/200000)⟩⟩, ⟨.polynomial 64, [44, 46, 11], ⟨259, true, (481141/1000000)⟩⟩, ⟨.polynomial 65, [31, 54, 35], ⟨278, true, (432063/1000000)⟩⟩, ⟨.polynomial 66, [21, 83, 75], ⟨389, true, (21463/50000)⟩⟩, ⟨.polynomial 102, [81, 32, 17], ⟨146, true, (428127/1000000)⟩⟩, ⟨.polynomial 68, [33, 56, 37], ⟨469, true, (216047/500000)⟩⟩, ⟨.polynomial 70, [40, 16, 38], ⟨569, true, (356101/1000000)⟩⟩, ⟨.polynomial 71, [100, 57, 99, 11, 71], ⟨29, true, (112521/1000000)⟩⟩]
def state82 : List Endpoint := [⟨29, true, (112521/1000000)⟩, ⟨569, true, (356101/1000000)⟩, ⟨469, true, (216047/500000)⟩, ⟨146, true, (428127/1000000)⟩, ⟨389, true, (21463/50000)⟩, ⟨278, true, (432063/1000000)⟩, ⟨259, true, (481141/1000000)⟩, ⟨245, true, (85853/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 111, [13, 37, 92, 48, 44], ⟨126, true, (204019/1000000)⟩⟩, ⟨.polynomial 73, [8, 62, 14, 87, 72], ⟨145, true, (13263/100000)⟩⟩, ⟨.polynomial 103, [15, 86, 60, 0, 72], ⟨149, true, (3297/31250)⟩⟩, ⟨.polynomial 104, [102, 42, 97, 60, 35], ⟨268, true, (69609/500000)⟩⟩, ⟨.polynomial 74, [101, 43, 98, 6, 36], ⟨468, true, (98353/500000)⟩⟩, ⟨.polynomial 75, [43, 88, 10, 90, 35], ⟨478, true, (196709/1000000)⟩⟩, ⟨.polynomial 105, [44, 88, 59, 91, 36], ⟨479, true, (139223/1000000)⟩⟩, ⟨.polynomial 76, [7, 88, 102, 18, 82], ⟨129, true, (112557/1000000)⟩⟩]
def state83 : List Endpoint := [⟨129, true, (112557/1000000)⟩, ⟨479, true, (139223/1000000)⟩, ⟨478, true, (196709/1000000)⟩, ⟨468, true, (98353/500000)⟩, ⟨268, true, (69609/500000)⟩, ⟨149, true, (3297/31250)⟩, ⟨145, true, (13263/100000)⟩, ⟨126, true, (204019/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨129, true, (112557/1000000)⟩, ⟨479, true, (139223/1000000)⟩, ⟨478, true, (196709/1000000)⟩, ⟨468, true, (98353/500000)⟩, ⟨268, true, (69609/500000)⟩, ⟨149, true, (3297/31250)⟩, ⟨126, true, (204019/1000000)⟩, ⟨569, true, (356101/1000000)⟩, ⟨146, true, (428127/1000000)⟩, ⟨389, true, (21463/50000)⟩, ⟨259, true, (481141/1000000)⟩, ⟨245, true, (85853/200000)⟩, ⟨239, true, (120339/250000)⟩, ⟨237, true, (355977/1000000)⟩, ⟨78, true, (214039/500000)⟩, ⟨289, true, (361627/500000)⟩, ⟨124, true, (191041/250000)⟩, ⟨89, true, (191033/250000)⟩, ⟨278, false, (591657/1000000)⟩, ⟨78, false, (579413/1000000)⟩, ⟨579, true, (67509/500000)⟩, ⟨27, true, (28173/200000)⟩, ⟨17, true, (102681/500000)⟩, ⟨457, true, (64267/500000)⟩, ⟨456, true, (48653/200000)⟩, ⟨67, true, (149083/1000000)⟩, ⟨378, true, (12163/50000)⟩, ⟨469, false, (295937/500000)⟩, ⟨146, false, (579427/1000000)⟩, ⟨16, true, (205367/1000000)⟩, ⟨169, true, (28059/200000)⟩, ⟨467, true, (93009/500000)⟩, ⟨267, true, (21641/200000)⟩, ⟨247, true, (393287/1000000)⟩, ⟨689, true, (393273/1000000)⟩, ⟨679, true, (108199/1000000)⟩, ⟨678, true, (37199/200000)⟩, ⟨689, false, (523673/1000000)⟩, ⟨127, true, (259787/1000000)⟩, ⟨157, true, (12319/100000)⟩, ⟨279, true, (11929/62500)⟩, ⟨69, true, (129911/500000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 33, 34, 36, 37, 39, 42, 44, 45, 46, 47, 48, 49, 53, 56, 57, 61, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 112, [41, 56, 17, 35, 37], ⟨79, true, (204023/1000000)⟩⟩, ⟨.polynomial 78, [70, 42, 10, 76, 13, 71, 45], ⟨36, true, (31047/250000)⟩⟩, ⟨.polynomial 80, [34, 19, 37, 76, 42, 72, 21], ⟨269, true, (193487/1000000)⟩⟩, ⟨.polynomial 83, [73, 43, 37, 24, 20, 35, 21], ⟨69, true, (263381/1000000)⟩⟩, ⟨.polynomial 86, [36, 9, 39, 20, 1, 65, 32], ⟨279, true, (193453/1000000)⟩⟩, ⟨.polynomial 87, [74, 6, 14, 38, 17, 7, 49], ⟨347, true, (78853/250000)⟩⟩, ⟨.polynomial 29, [83, 45, 22, 78, 82, 29, 60], ⟨257, true, (1559/10000)⟩⟩, ⟨.polynomial 30, [76, 37, 16, 13, 22, 72, 56], ⟨168, true, (222961/1000000)⟩⟩]
def state84 : List Endpoint := [⟨168, true, (222961/1000000)⟩, ⟨257, true, (1559/10000)⟩, ⟨347, true, (78853/250000)⟩, ⟨279, true, (193453/1000000)⟩, ⟨69, true, (263381/1000000)⟩, ⟨269, true, (193487/1000000)⟩, ⟨36, true, (31047/250000)⟩, ⟨79, true, (204023/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 90, [19, 66, 70, 46, 18, 69, 55], ⟨157, true, (62081/500000)⟩⟩, ⟨.polynomial 91, [20, 43, 71, 13, 19, 12, 56], ⟨568, true, (315357/1000000)⟩⟩, ⟨.polynomial 92, [26, 45, 71, 7, 43, 40, 37], ⟨127, true, (6583/25000)⟩⟩, ⟨.polynomial 93, [9, 40, 76], ⟨13, true, (84511/200000)⟩⟩, ⟨.polynomial 35, [41, 82, 4], ⟨18, true, (32583/62500)⟩⟩, ⟨.polynomial 107, [83, 9, 64], ⟨689, false, (260057/500000)⟩⟩, ⟨.polynomial 108, [62, 3, 75], ⟨247, false, (20807/40000)⟩⟩, ⟨.polynomial 42, [47, 19, 51], ⟨278, true, (216709/500000)⟩⟩]
def state85 : List Endpoint := [⟨278, true, (216709/500000)⟩, ⟨247, false, (20807/40000)⟩, ⟨689, false, (260057/500000)⟩, ⟨18, true, (32583/62500)⟩, ⟨13, true, (84511/200000)⟩, ⟨127, true, (6583/25000)⟩, ⟨568, true, (315357/1000000)⟩, ⟨157, true, (62081/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 48, [47, 17, 51], ⟨469, true, (2709/6250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 82, 46, 15, 31, 43, 76], ⟨678, true, (46743/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [73, 83, 47, 16, 17, 82, 76], ⟨679, true, (27161/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 84, 48, 17, 36, 28, 76], ⟨689, true, (98529/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 11, 42, 92, 97, 31, 36], ⟨247, true, (394121/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 12, 43, 93, 96, 88, 27], ⟨267, true, (108643/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [74, 42, 21, 94, 95, 46, 5], ⟨467, true, (187423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [42, 5, 93, 48, 101, 36, 92], ⟨236, true, (135209/1000000)⟩⟩]
def state86 : List Endpoint := [⟨236, true, (135209/1000000)⟩, ⟨467, true, (187423/1000000)⟩, ⟨267, true, (108643/1000000)⟩, ⟨247, true, (394121/1000000)⟩, ⟨689, true, (98529/250000)⟩, ⟨679, true, (27161/250000)⟩, ⟨678, true, (46743/250000)⟩, ⟨469, true, (2709/6250)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨236, true, (135209/1000000)⟩, ⟨467, true, (187423/1000000)⟩, ⟨267, true, (108643/1000000)⟩, ⟨247, true, (394121/1000000)⟩, ⟨689, true, (98529/250000)⟩, ⟨679, true, (27161/250000)⟩, ⟨678, true, (46743/250000)⟩, ⟨278, true, (216709/500000)⟩, ⟨247, false, (20807/40000)⟩, ⟨689, false, (260057/500000)⟩, ⟨18, true, (32583/62500)⟩, ⟨13, true, (84511/200000)⟩, ⟨127, true, (6583/25000)⟩, ⟨568, true, (315357/1000000)⟩, ⟨257, true, (1559/10000)⟩, ⟨347, true, (78853/250000)⟩, ⟨279, true, (193453/1000000)⟩, ⟨69, true, (263381/1000000)⟩, ⟨269, true, (193487/1000000)⟩, ⟨129, true, (112557/1000000)⟩, ⟨479, true, (139223/1000000)⟩, ⟨268, true, (69609/500000)⟩, ⟨149, true, (3297/31250)⟩, ⟨126, true, (204019/1000000)⟩, ⟨569, true, (356101/1000000)⟩, ⟨146, true, (428127/1000000)⟩, ⟨389, true, (21463/50000)⟩, ⟨245, true, (85853/200000)⟩, ⟨78, true, (214039/500000)⟩, ⟨78, false, (579413/1000000)⟩, ⟨27, true, (28173/200000)⟩, ⟨67, true, (149083/1000000)⟩, ⟨378, true, (12163/50000)⟩, ⟨389, false, (7818060614837/12550000000000)⟩, ⟨349, false, (25668609283/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (25668609283/31500500000)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25, 28, 29, 30, 31, 32, 33, 35, 38, 43, 45, 49, 50, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [29, 6, 57, 31, 58, 45, 44], ⟨169, true, (140857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [42, 5, 18, 58, 42], ⟨68, false, (109499/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [42, 54, 25, 2, 9, 34, 48], ⟨678, true, (187417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [42, 51, 15, 6, 42], ⟨127, false, (194687/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [43, 52, 16, 7, 43], ⟨147, false, (109527/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [13, 6, 7, 60, 44, 0], ⟨146, false, (57589/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [44, 26, 22, 9, 62, 59, 32], ⟨378, true, (244201/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [43, 20, 28, 61, 37, 66, 35], ⟨67, true, (74883/500000)⟩⟩]
def state87 : List Endpoint := [⟨67, true, (74883/500000)⟩, ⟨378, true, (244201/1000000)⟩, ⟨146, false, (57589/100000)⟩, ⟨147, false, (109527/500000)⟩, ⟨127, false, (194687/500000)⟩, ⟨678, true, (187417/1000000)⟩, ⟨68, false, (109499/500000)⟩, ⟨169, true, (140857/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [43, 12, 26, 29, 35, 58, 57], ⟨456, true, (244201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 29, 60, 24, 61, 34, 8], ⟨167, true, (37443/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [43, 53, 61, 3, 21, 20, 68], ⟨17, true, (206143/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 1, 12, 59, 60, 58, 35], ⟨579, true, (135487/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [21, 55, 17, 9, 10, 53], ⟨78, false, (575843/1000000)⟩⟩, ⟨.polynomial 53, [5, 18], ⟨89, true, (38263/50000)⟩⟩, ⟨.polynomial 54, [16, 4], ⟨124, true, (153053/200000)⟩⟩, ⟨.polynomial 2, [70, 69, 6], ⟨245, true, (430201/1000000)⟩⟩]
def state88 : List Endpoint := [⟨245, true, (430201/1000000)⟩, ⟨124, true, (153053/200000)⟩, ⟨89, true, (38263/50000)⟩, ⟨78, false, (575843/1000000)⟩, ⟨579, true, (135487/1000000)⟩, ⟨17, true, (206143/1000000)⟩, ⟨167, true, (37443/250000)⟩, ⟨456, true, (244201/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨245, true, (430201/1000000)⟩, ⟨124, true, (153053/200000)⟩, ⟨89, true, (38263/50000)⟩, ⟨78, false, (575843/1000000)⟩, ⟨579, true, (135487/1000000)⟩, ⟨17, true, (206143/1000000)⟩, ⟨378, true, (244201/1000000)⟩, ⟨146, false, (57589/100000)⟩, ⟨127, false, (194687/500000)⟩, ⟨267, true, (108643/1000000)⟩, ⟨247, true, (394121/1000000)⟩, ⟨679, true, (27161/250000)⟩, ⟨127, true, (6583/25000)⟩, ⟨257, true, (1559/10000)⟩, ⟨279, true, (193453/1000000)⟩, ⟨129, true, (112557/1000000)⟩, ⟨149, true, (3297/31250)⟩, ⟨125, false, (10267940141/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (13542877/125500000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 9, 10, 12, 18, 19, 21, 28, 30, 32, 35, 38, 53, 54, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 64, [13, 14, 4], ⟨259, true, (12121/25000)⟩⟩, ⟨.polynomial 66, [7, 28, 21], ⟨389, true, (430201/1000000)⟩⟩, ⟨.polynomial 73, [2, 18, 3, 28, 20], ⟨145, true, (132981/1000000)⟩⟩, ⟨.polynomial 103, [4, 27, 18, 0, 20], ⟨149, true, (52851/500000)⟩⟩, ⟨.polynomial 105, [14, 26, 18, 29, 12], ⟨479, true, (140339/1000000)⟩⟩, ⟨.polynomial 80, [14, 7, 16, 41, 19, 38, 8], ⟨269, true, (97991/500000)⟩⟩, ⟨.polynomial 86, [15, 2, 17, 7, 0, 31, 13], ⟨279, true, (4899/25000)⟩⟩, ⟨.polynomial 90, [7, 29, 33, 19, 6, 32, 25], ⟨157, true, (125029/1000000)⟩⟩]
def state89 : List Endpoint := [⟨157, true, (125029/1000000)⟩, ⟨279, true, (4899/25000)⟩, ⟨269, true, (97991/500000)⟩, ⟨479, true, (140339/1000000)⟩, ⟨149, true, (52851/500000)⟩, ⟨145, true, (132981/1000000)⟩, ⟨389, true, (430201/1000000)⟩, ⟨259, true, (12121/25000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [27, 0, 13, 42, 45, 8, 9], ⟨247, true, (197373/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [27, 4, 2, 0, 41, 38, 7], ⟨378, true, (3826/15625)⟩⟩, ⟨.polynomial 66, [0, 37, 30], ⟨389, true, (26929/62500)⟩⟩]
def state90 : List Endpoint := [⟨389, true, (26929/62500)⟩, ⟨378, true, (3826/15625)⟩, ⟨247, true, (197373/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor2 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor3 : Polynomial := [(1,[4]),(-1,[3])]
def factor4 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-26929/62500),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor16 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[0]), ((-31/251),[])]
def factor18 : Polynomial := [(1,[1]), ((-31/251),[])]
def factor19 : Polynomial := [(-1,[3]), ((220/251),[])]
def factor20 : Polynomial := [(1,[4]), ((-311257/500000),[])]
def factor21 : Polynomial := [(1,[7]), ((-43301/200000),[])]
def factor22 : Polynomial := [(-1,[8]), ((110777/200000),[])]
def factor23 : Polynomial := [(-1,[0]), ((301287/1000000),[])]
def factor24 : Polynomial := [(-1,[10]), (1,[])]
def factor25 : Polynomial := [(1,[2]), ((-311257/500000),[])]
def factor26 : Polynomial := [(-1,[9]), ((156699/200000),[])]
def factor27 : Polynomial := [(-1,[2]), ((220/251),[])]
def factor28 : Polynomial := [(-1,[13]), (1,[])]
def factor29 : Polynomial := [(1,[8]), ((-32091/100000),[])]
def factor30 : Polynomial := [(-1,[4]), ((220/251),[])]
def factor31 : Polynomial := [(-1,[5]), ((220/251),[])]
def factor32 : Polynomial := [(1,[12]), ((-31/251),[])]
def factor33 : Polynomial := [(1,[6]), ((-324543/1000000),[])]
def factor34 : Polynomial := [(1,[11]), ((-31/251),[])]
def factor35 : Polynomial := [(1,[13]), ((-55583/62500),[])]
def factor36 : Polynomial := [(-1,[11]), ((49191/100000),[])]
def factor37 : Polynomial := [(-1,[6]), ((110777/200000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37], [(1,[17, 18]), (100,[18, 19]), (16,[17, 20]), (14,[18, 21]), (16,[17, 22]), (68,[23, 24]), (12,[25, 21]), (4,[25, 26]), (70,[27, 28]), (15,[19, 29]), (3,[30, 31]), (84,[20, 21]), (16,[20, 26]), (4,[31, 22]), (24,[31, 24]), (15,[31, 32]), (43,[33, 34]), (68,[21, 24]), (34,[22, 34]), (34,[26, 24]), (62,[24, 35]), (82,[34, 32]), (3,[0]), (31,[20, 33]), (54,[1, 31]), (25,[1, 36]), (42,[2, 27]), (31,[3, 37]), (1,[4]), (68,[5]), (16,[6]), (68,[7]), (99,[8]), (84,[9]), (54,[10]), (45,[11]), (25,[12]), (15,[13]), (11,[14]), (12,[15]), (45,[16])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t7
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨24, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (26929/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((26929/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (31/251) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (31/251) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (311257/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (43301/200000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (110777/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (301287/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (311257/500000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (156699/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (32091/100000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (31/251) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (324543/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (31/251) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (55583/62500) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (49191/100000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (110777/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR hQRS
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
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
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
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
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  exact weighted_false p hbox hs hstate90


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmppmmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmpmpmp
