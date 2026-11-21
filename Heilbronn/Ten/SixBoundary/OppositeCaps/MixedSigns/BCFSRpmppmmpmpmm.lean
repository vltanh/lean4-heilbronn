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

/-! The scalar contradiction of the BC/FS route Rpmppmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmpmpmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (10786796693/15750250000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (21605027/50200000)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨24, false, (19083889243583/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6729499189/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (2762173995331/12550000000000)⟩, ⟨134, true, (24968151/50200000)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4102398533749/10040000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (976413779/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2247229091/12600200000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (10786796693/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((10786796693/15750250000))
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
    cap_seed hs (4,8,9) false (43560490149/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43560490149/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (41840709619/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((41840709619/63001000000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4102398533749/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4102398533749/10040000000000))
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 1 4 7 8 9
def clause : Clause := [[(-1,[478, 19]), (-1,[789, 14]), (1,[489, 17]), (-1,[479, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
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
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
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
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 7 9 0 4 1 8
def clause : Clause := [[(-1,[14, 789]), (1,[148, 79]), (-1,[18, 479]), (-1,[48, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.supportPent (6,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (-1,[78, 179]), (1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 6 4 5 7 9
def clause : Clause := [[(1,[457, 269]), (-1,[579, 246]), (-1,[479, 256]), (-1,[459, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C128

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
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
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C105.terms (by
      have h := p.upper_area.1
      norm_num [C105.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    signed_clause hs C128.terms (by simpa [C128.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 64, 46], ⟨245, true, (58563/200000)⟩⟩, ⟨.polynomial 1, [56, 49, 39], ⟨349, true, (406093/1000000)⟩⟩, ⟨.polynomial 2, [96, 63, 94, 68, 17], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [72, 67, 71, 68, 19], ⟨126, true, (154271/1000000)⟩⟩, ⟨.polynomial 4, [72, 66, 70, 68, 20], ⟨269, true, (136137/1000000)⟩⟩, ⟨.polynomial 5, [94, 56, 92, 58, 33], ⟨356, true, (32243/200000)⟩⟩, ⟨.polynomial 6, [79, 60, 77, 62, 26], ⟨138, true, (109399/1000000)⟩⟩, ⟨.polynomial 7, [78, 5, 77, 61, 27], ⟨389, true, (96537/1000000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (96537/1000000)⟩, ⟨138, true, (109399/1000000)⟩, ⟨356, true, (32243/200000)⟩, ⟨269, true, (136137/1000000)⟩, ⟨126, true, (154271/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨349, true, (406093/1000000)⟩, ⟨245, true, (58563/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 47, 74, 49, 23], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [101, 48, 86, 78, 35], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [98, 46, 87, 63, 34], ⟨139, true, (119509/1000000)⟩⟩, ⟨.polynomial 11, [78, 42, 69, 2, 18], ⟨478, true, (25443/200000)⟩⟩, ⟨.polynomial 12, [78, 48, 2, 55, 22], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [47, 102, 61, 94, 2, 93, 35], ⟨137, true, (68587/500000)⟩⟩, ⟨.polynomial 14, [2, 91, 45, 98, 5, 92, 16], ⟨17, true, (12037/125000)⟩⟩, ⟨.polynomial 15, [14, 89, 58, 105, 81, 95, 25], ⟨47, true, (26673/200000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (26673/200000)⟩, ⟨17, true, (12037/125000)⟩, ⟨137, true, (68587/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨478, true, (25443/200000)⟩, ⟨139, true, (119509/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 92, 58, 101, 67, 98, 37], ⟨346, true, (130347/1000000)⟩⟩, ⟨.polynomial 17, [105, 81, 68, 110, 104, 82, 36], ⟨16, true, (13369/125000)⟩⟩, ⟨.polynomial 18, [69, 81, 67, 83, 11, 82, 37], ⟨168, true, (24609/250000)⟩⟩, ⟨.polynomial 19, [112, 70, 83, 107, 110, 72, 37], ⟨56, true, (452/3125)⟩⟩, ⟨.polynomial 20, [103, 13, 96, 76, 102, 71, 48], ⟨468, true, (24963/200000)⟩⟩, ⟨.polynomial 21, [1, 14, 97, 74, 100, 72, 49], ⟨568, true, (18481/125000)⟩⟩, ⟨.polynomial 22, [21, 73, 86, 78, 90, 75, 40], ⟨456, true, (191541/1000000)⟩⟩, ⟨.polynomial 23, [91, 9, 83, 79, 90, 74, 41], ⟨467, true, (128729/1000000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (128729/1000000)⟩, ⟨456, true, (191541/1000000)⟩, ⟨568, true, (18481/125000)⟩, ⟨468, true, (24963/200000)⟩, ⟨56, true, (452/3125)⟩, ⟨168, true, (24609/250000)⟩, ⟨16, true, (13369/125000)⟩, ⟨346, true, (130347/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [11, 96, 14, 7, 90, 75, 39], ⟨369, true, (98459/1000000)⟩⟩, ⟨.polynomial 25, [114, 66, 105, 81, 111, 72, 51], ⟨357, true, (35641/200000)⟩⟩, ⟨.polynomial 26, [106, 66, 101, 73, 105, 67, 52], ⟨578, true, (14813/125000)⟩⟩, ⟨.polynomial 27, [85, 14, 58, 96, 84, 68, 30], ⟨279, true, (7819/50000)⟩⟩, ⟨.polynomial 28, [122, 65, 97, 108, 120, 73, 54], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 29, [98, 61, 16, 89, 19, 5, 42], ⟨167, true, (2457/25000)⟩⟩, ⟨.polynomial 30, [17, 89, 20, 9, 96, 11, 45], ⟨689, true, (2043/20000)⟩⟩, ⟨.polynomial 31, [100, 62, 18, 89, 21, 19, 44], ⟨178, true, (118849/1000000)⟩⟩]
def state3 : List Endpoint := [⟨178, true, (118849/1000000)⟩, ⟨689, true, (2043/20000)⟩, ⟨167, true, (2457/25000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨279, true, (7819/50000)⟩, ⟨578, true, (14813/125000)⟩, ⟨357, true, (35641/200000)⟩, ⟨369, true, (98459/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [121, 66, 113, 80, 120, 67, 36], ⟨79, true, (120213/1000000)⟩⟩, ⟨.polynomial 33, [102, 64, 74, 90, 100, 66, 35], ⟨127, true, (168399/1000000)⟩⟩, ⟨.polynomial 34, [121, 16, 85], ⟨13, true, (36619/125000)⟩⟩, ⟨.polynomial 35, [19, 20, 76], ⟨14, true, (322661/1000000)⟩⟩, ⟨.polynomial 36, [119, 112, 15], ⟨48, true, (62163/200000)⟩⟩, ⟨.polynomial 37, [21, 4, 28], ⟨49, true, (356817/1000000)⟩⟩, ⟨.polynomial 38, [118, 23, 75], ⟨15, true, (35287/125000)⟩⟩, ⟨.polynomial 39, [119, 6, 74], ⟨59, true, (306213/1000000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (306213/1000000)⟩, ⟨15, true, (35287/125000)⟩, ⟨49, true, (356817/1000000)⟩, ⟨48, true, (62163/200000)⟩, ⟨14, true, (322661/1000000)⟩, ⟨13, true, (36619/125000)⟩, ⟨127, true, (168399/1000000)⟩, ⟨79, true, (120213/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [22, 116, 21], ⟨18, true, (74597/250000)⟩⟩, ⟨.polynomial 41, [113, 37, 92], ⟨123, true, (340271/1000000)⟩⟩, ⟨.polynomial 42, [110, 106, 19], ⟨245, true, (377541/1000000)⟩⟩, ⟨.polynomial 43, [107, 102, 21], ⟨258, true, (41731/125000)⟩⟩, ⟨.polynomial 44, [15, 16, 79], ⟨259, true, (381039/1000000)⟩⟩, ⟨.polynomial 45, [41, 104, 26], ⟨128, true, (345707/1000000)⟩⟩, ⟨.polynomial 46, [105, 41, 15], ⟨289, true, (331287/1000000)⟩⟩, ⟨.polynomial 47, [88, 23, 17], ⟨146, true, (320009/1000000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (320009/1000000)⟩, ⟨289, true, (331287/1000000)⟩, ⟨128, true, (345707/1000000)⟩, ⟨259, true, (381039/1000000)⟩, ⟨258, true, (41731/125000)⟩, ⟨245, true, (377541/1000000)⟩, ⟨123, true, (340271/1000000)⟩, ⟨18, true, (74597/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨146, true, (320009/1000000)⟩, ⟨289, true, (331287/1000000)⟩, ⟨128, true, (345707/1000000)⟩, ⟨259, true, (381039/1000000)⟩, ⟨258, true, (41731/125000)⟩, ⟨245, true, (377541/1000000)⟩, ⟨123, true, (340271/1000000)⟩, ⟨18, true, (74597/250000)⟩, ⟨59, true, (306213/1000000)⟩, ⟨15, true, (35287/125000)⟩, ⟨49, true, (356817/1000000)⟩, ⟨48, true, (62163/200000)⟩, ⟨14, true, (322661/1000000)⟩, ⟨13, true, (36619/125000)⟩, ⟨127, true, (168399/1000000)⟩, ⟨79, true, (120213/1000000)⟩, ⟨178, true, (118849/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨279, true, (7819/50000)⟩, ⟨578, true, (14813/125000)⟩, ⟨357, true, (35641/200000)⟩, ⟨369, true, (98459/1000000)⟩, ⟨467, true, (128729/1000000)⟩, ⟨456, true, (191541/1000000)⟩, ⟨56, true, (452/3125)⟩, ⟨168, true, (24609/250000)⟩, ⟨16, true, (13369/125000)⟩, ⟨346, true, (130347/1000000)⟩, ⟨47, true, (26673/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨478, true, (25443/200000)⟩, ⟨139, true, (119509/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩, ⟨389, true, (96537/1000000)⟩, ⟨138, true, (109399/1000000)⟩, ⟨356, true, (32243/200000)⟩, ⟨126, true, (154271/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨24, false, (19083889243583/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (2762173995331/12550000000000)⟩, ⟨134, true, (24968151/50200000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 89, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 112, 114, 116, 117, 119, 124, 125, 128, 131, 133, 134, 135, 137, 138, 139, 140, 142, 143] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [75, 30, 16], ⟨148, true, (42383/125000)⟩⟩, ⟨.polynomial 49, [23, 34, 71], ⟨469, true, (40621/125000)⟩⟩, ⟨.polynomial 50, [32, 35, 71], ⟨489, true, (161727/500000)⟩⟩, ⟨.polynomial 51, [77, 22, 19], ⟨158, true, (330353/1000000)⟩⟩, ⟨.polynomial 52, [15, 72], ⟨248, true, (126011/1000000)⟩⟩, ⟨.polynomial 53, [18, 70], ⟨17, true, (53853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 33, 104, 107, 103, 26, 84], ⟨567, true, (10267/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [73, 89, 33, 108, 18, 92, 6], ⟨468, true, (31673/200000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (31673/200000)⟩, ⟨567, true, (10267/100000)⟩, ⟨17, true, (53853/500000)⟩, ⟨248, true, (126011/1000000)⟩, ⟨158, true, (330353/1000000)⟩, ⟨489, true, (161727/500000)⟩, ⟨469, true, (40621/125000)⟩, ⟨148, true, (42383/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [72, 83, 2, 36, 107, 93, 43], ⟨378, true, (2997/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [73, 84, 3, 37, 17, 85, 82], ⟨579, true, (119333/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 84, 4, 107, 114, 100, 47], ⟨267, true, (101633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [71, 1, 26, 108, 117, 16, 102], ⟨247, true, (177713/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [72, 2, 27, 109, 110, 35, 10], ⟨467, true, (28727/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [73, 3, 28, 110, 24, 90, 10], ⟨478, true, (20607/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [73, 39, 109, 40, 121, 20, 108], ⟨236, true, (123539/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [72, 51, 105, 0, 118, 115, 112], ⟨67, true, (28993/250000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (28993/250000)⟩, ⟨236, true, (123539/1000000)⟩, ⟨478, true, (20607/125000)⟩, ⟨467, true, (28727/200000)⟩, ⟨247, true, (177713/500000)⟩, ⟨267, true, (101633/1000000)⟩, ⟨579, true, (119333/1000000)⟩, ⟨378, true, (2997/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [72, 98, 53, 1, 20, 99, 12], ⟨568, true, (85683/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [73, 99, 54, 2, 105, 8, 33], ⟨678, true, (125999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 100, 55, 3, 36, 98, 90], ⟨679, true, (10193/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 101, 56, 4, 20, 53, 90], ⟨689, true, (31851/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [75, 101, 9, 5, 52, 51, 92], ⟨169, true, (24557/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 44, 111, 113, 126, 33, 30], ⟨16, true, (75809/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [76, 45, 112, 114, 60, 32, 30], ⟨69, true, (167117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [77, 46, 113, 115, 114, 26], ⟨269, true, (75207/500000)⟩⟩]
def state8 : List Endpoint := [⟨269, true, (75207/500000)⟩, ⟨69, true, (167117/1000000)⟩, ⟨16, true, (75809/500000)⟩, ⟨169, true, (24557/250000)⟩, ⟨689, true, (31851/250000)⟩, ⟨679, true, (10193/100000)⟩, ⟨678, true, (125999/1000000)⟩, ⟨568, true, (85683/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨269, true, (75207/500000)⟩, ⟨69, true, (167117/1000000)⟩, ⟨16, true, (75809/500000)⟩, ⟨169, true, (24557/250000)⟩, ⟨689, true, (31851/250000)⟩, ⟨679, true, (10193/100000)⟩, ⟨678, true, (125999/1000000)⟩, ⟨568, true, (85683/500000)⟩, ⟨67, true, (28993/250000)⟩, ⟨236, true, (123539/1000000)⟩, ⟨478, true, (20607/125000)⟩, ⟨467, true, (28727/200000)⟩, ⟨247, true, (177713/500000)⟩, ⟨267, true, (101633/1000000)⟩, ⟨468, true, (31673/200000)⟩, ⟨567, true, (10267/100000)⟩, ⟨248, true, (126011/1000000)⟩, ⟨146, true, (320009/1000000)⟩, ⟨128, true, (345707/1000000)⟩, ⟨259, true, (381039/1000000)⟩, ⟨245, true, (377541/1000000)⟩, ⟨18, true, (74597/250000)⟩, ⟨14, true, (322661/1000000)⟩, ⟨127, true, (168399/1000000)⟩, ⟨79, true, (120213/1000000)⟩, ⟨178, true, (118849/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨279, true, (7819/50000)⟩, ⟨578, true, (14813/125000)⟩, ⟨369, true, (98459/1000000)⟩, ⟨456, true, (191541/1000000)⟩, ⟨56, true, (452/3125)⟩, ⟨168, true, (24609/250000)⟩, ⟨47, true, (26673/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (119509/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (109399/1000000)⟩, ⟨356, true, (32243/200000)⟩, ⟨126, true, (154271/1000000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (2762173995331/12550000000000)⟩, ⟨134, true, (24968151/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 24, 26, 27, 29, 31, 36, 38, 39, 40, 41, 42, 43, 45, 47, 48, 49, 52, 53, 55, 56, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 93, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 128, 129, 130, 131] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [55, 30, 82, 84, 54, 73], ⟨146, false, (76743/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 18, 40, 85, 87, 79, 38], ⟨368, true, (4737/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [56, 72, 25, 14, 60, 58], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [57, 73, 26, 15, 55, 39], ⟨279, false, (388653/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [58, 74, 27, 16, 87, 38], ⟨479, true, (56631/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [59, 75, 28, 17, 24, 76, 73], ⟨579, true, (61781/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 1, 80, 85, 81, 23, 9], ⟨167, true, (60073/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 0, 18, 77, 103, 102, 101], ⟨27, true, (129399/1000000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (129399/1000000)⟩, ⟨167, true, (60073/500000)⟩, ⟨579, true, (61781/500000)⟩, ⟨479, true, (56631/500000)⟩, ⟨279, false, (388653/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (4737/50000)⟩, ⟨146, false, (76743/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [50, 74, 3, 18, 30, 29, 96], ⟨17, true, (78767/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [51, 75, 4, 19, 94, 27, 45], ⟨127, true, (10909/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [52, 76, 5, 20, 27, 42, 13], ⟨167, true, (32023/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 77, 5, 39, 88, 48, 46], ⟨137, true, (6943/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 78, 6, 40, 50, 10, 41], ⟨367, true, (10441/100000)⟩⟩, ⟨.polynomial 54, [26, 2], ⟨124, true, (29463/40000)⟩⟩, ⟨.polynomial 55, [27, 19], ⟨249, true, (710413/1000000)⟩⟩, ⟨.polynomial 56, [107, 17, 90], ⟨13, true, (168809/500000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (168809/500000)⟩, ⟨249, true, (710413/1000000)⟩, ⟨124, true, (29463/40000)⟩, ⟨367, true, (10441/100000)⟩, ⟨137, true, (6943/40000)⟩, ⟨167, true, (32023/250000)⟩, ⟨127, true, (10909/50000)⟩, ⟨17, true, (78767/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [108, 24, 3], ⟨37, true, (156691/500000)⟩⟩, ⟨.polynomial 58, [107, 104, 31], ⟨48, true, (68873/200000)⟩⟩, ⟨.polynomial 59, [51, 42, 13], ⟨49, true, (9171/25000)⟩⟩, ⟨.polynomial 60, [108, 10, 88], ⟨15, true, (171767/500000)⟩⟩, ⟨.polynomial 61, [51, 107, 27], ⟨58, true, (204503/500000)⟩⟩, ⟨.polynomial 62, [29, 108, 27], ⟨78, true, (334971/1000000)⟩⟩, ⟨.polynomial 63, [109, 23, 26], ⟨89, true, (387521/1000000)⟩⟩, ⟨.polynomial 64, [32, 105, 61], ⟨235, true, (188877/500000)⟩⟩]
def state11 : List Endpoint := [⟨235, true, (188877/500000)⟩, ⟨89, true, (387521/1000000)⟩, ⟨78, true, (334971/1000000)⟩, ⟨58, true, (204503/500000)⟩, ⟨15, true, (171767/500000)⟩, ⟨49, true, (9171/25000)⟩, ⟨48, true, (68873/200000)⟩, ⟨37, true, (156691/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [33, 63, 99], ⟨123, true, (37081/100000)⟩⟩, ⟨.polynomial 66, [34, 38, 12], ⟨237, true, (164791/500000)⟩⟩, ⟨.polynomial 67, [35, 26, 55], ⟨239, true, (93103/250000)⟩⟩, ⟨.polynomial 68, [81, 17, 97], ⟨247, false, (113063/200000)⟩⟩, ⟨.polynomial 69, [54, 18, 97], ⟨125, true, (442839/1000000)⟩⟩, ⟨.polynomial 70, [111, 110, 36], ⟨258, true, (178683/500000)⟩⟩, ⟨.polynomial 71, [56, 57, 24], ⟨259, true, (411601/1000000)⟩⟩, ⟨.polynomial 72, [44, 112, 37], ⟨278, true, (40079/125000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (40079/125000)⟩, ⟨259, true, (411601/1000000)⟩, ⟨258, true, (178683/500000)⟩, ⟨125, true, (442839/1000000)⟩, ⟨247, false, (113063/200000)⟩, ⟨239, true, (93103/250000)⟩, ⟨237, true, (164791/500000)⟩, ⟨123, true, (37081/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [113, 32, 36], ⟨289, true, (185409/500000)⟩⟩, ⟨.polynomial 1, [112, 107, 28], ⟨349, true, (85271/200000)⟩⟩, ⟨.polynomial 74, [104, 44, 59], ⟨148, true, (75341/200000)⟩⟩, ⟨.polynomial 75, [45, 30, 101], ⟨489, true, (185559/500000)⟩⟩, ⟨.polynomial 76, [51, 30, 41], ⟨569, true, (164081/500000)⟩⟩, ⟨.polynomial 2, [133, 73, 132, 22, 91], ⟨29, true, (53159/500000)⟩⟩, ⟨.polynomial 77, [13, 54, 124, 24, 86], ⟨234, true, (138513/1000000)⟩⟩, ⟨.polynomial 78, [25, 52, 123, 29, 11], ⟨126, true, (33663/200000)⟩⟩]
def state13 : List Endpoint := [⟨126, true, (33663/200000)⟩, ⟨234, true, (138513/1000000)⟩, ⟨29, true, (53159/500000)⟩, ⟨569, true, (164081/500000)⟩, ⟨489, true, (185559/500000)⟩, ⟨148, true, (75341/200000)⟩, ⟨349, true, (85271/200000)⟩, ⟨289, true, (185409/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨126, true, (33663/200000)⟩, ⟨234, true, (138513/1000000)⟩, ⟨29, true, (53159/500000)⟩, ⟨569, true, (164081/500000)⟩, ⟨489, true, (185559/500000)⟩, ⟨148, true, (75341/200000)⟩, ⟨349, true, (85271/200000)⟩, ⟨289, true, (185409/500000)⟩, ⟨278, true, (40079/125000)⟩, ⟨259, true, (411601/1000000)⟩, ⟨258, true, (178683/500000)⟩, ⟨125, true, (442839/1000000)⟩, ⟨247, false, (113063/200000)⟩, ⟨239, true, (93103/250000)⟩, ⟨237, true, (164791/500000)⟩, ⟨123, true, (37081/100000)⟩, ⟨235, true, (188877/500000)⟩, ⟨89, true, (387521/1000000)⟩, ⟨78, true, (334971/1000000)⟩, ⟨58, true, (204503/500000)⟩, ⟨15, true, (171767/500000)⟩, ⟨49, true, (9171/25000)⟩, ⟨48, true, (68873/200000)⟩, ⟨37, true, (156691/500000)⟩, ⟨13, true, (168809/500000)⟩, ⟨249, true, (710413/1000000)⟩, ⟨124, true, (29463/40000)⟩, ⟨367, true, (10441/100000)⟩, ⟨137, true, (6943/40000)⟩, ⟨167, true, (32023/250000)⟩, ⟨127, true, (10909/50000)⟩, ⟨17, true, (78767/500000)⟩, ⟨27, true, (129399/1000000)⟩, ⟨579, true, (61781/500000)⟩, ⟨279, false, (388653/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (4737/50000)⟩, ⟨16, true, (75809/500000)⟩, ⟨679, true, (10193/100000)⟩, ⟨236, true, (123539/1000000)⟩, ⟨247, true, (177713/500000)⟩, ⟨267, true, (101633/1000000)⟩, ⟨245, true, (377541/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24968151/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 42, 45, 49, 52, 53, 60, 74, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [15, 82, 87, 83, 62], ⟨138, true, (3823/31250)⟩⟩, ⟨.polynomial 7, [88, 7, 14, 83, 63], ⟨389, true, (22511/200000)⟩⟩, ⟨.polynomial 79, [3, 6, 27, 84, 51], ⟨248, true, (35811/250000)⟩⟩, ⟨.polynomial 8, [43, 46, 28, 77, 61], ⟨479, true, (115003/1000000)⟩⟩, ⟨.polynomial 9, [100, 47, 93, 30, 71], ⟨129, true, (103041/1000000)⟩⟩, ⟨.polynomial 10, [29, 77, 94, 86, 70], ⟨139, true, (127769/1000000)⟩⟩, ⟨.polynomial 11, [46, 76, 14, 2, 40], ⟨478, true, (44981/250000)⟩⟩, ⟨.polynomial 12, [32, 79, 2, 82, 60], ⟨149, true, (25117/250000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (25117/250000)⟩, ⟨478, true, (44981/250000)⟩, ⟨139, true, (127769/1000000)⟩, ⟨129, true, (103041/1000000)⟩, ⟨479, true, (115003/1000000)⟩, ⟨248, true, (35811/250000)⟩, ⟨389, true, (22511/200000)⟩, ⟨138, true, (3823/31250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [3, 78, 15, 79, 42], ⟨189, true, (28347/250000)⟩⟩, ⟨.polynomial 81, [51, 40, 86, 41, 35, 99, 64], ⟨47, true, (8777/50000)⟩⟩, ⟨.polynomial 82, [80, 36, 1, 50, 81, 7, 66], ⟨178, true, (34833/250000)⟩⟩, ⟨.polynomial 18, [90, 21, 47, 22, 10, 96, 72], ⟨168, true, (28741/250000)⟩⟩, ⟨.polynomial 22, [54, 91, 97, 95, 98, 93, 72], ⟨456, true, (5087/25000)⟩⟩, ⟨.polynomial 23, [99, 41, 54, 96, 53, 92, 73], ⟨467, true, (151133/1000000)⟩⟩, ⟨.polynomial 83, [40, 50, 19, 53, 11, 93, 66], ⟨346, true, (155841/1000000)⟩⟩, ⟨.polynomial 24, [7, 54, 10, 0, 40, 94, 73], ⟨369, true, (107859/1000000)⟩⟩]
def state15 : List Endpoint := [⟨369, true, (107859/1000000)⟩, ⟨346, true, (155841/1000000)⟩, ⟨467, true, (151133/1000000)⟩, ⟨456, true, (5087/25000)⟩, ⟨168, true, (28741/250000)⟩, ⟨178, true, (34833/250000)⟩, ⟨47, true, (8777/50000)⟩, ⟨189, true, (28347/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [110, 90, 106, 99, 39, 93, 83], ⟨357, true, (45961/250000)⟩⟩, ⟨.polynomial 26, [107, 22, 35, 94, 36, 91, 84], ⟨578, true, (151983/1000000)⟩⟩, ⟨.polynomial 27, [26, 10, 88, 44, 25, 92, 65], ⟨279, true, (5611/31250)⟩⟩, ⟨.polynomial 84, [116, 22, 40, 104, 21, 6, 75], ⟨56, true, (168063/1000000)⟩⟩, ⟨.polynomial 28, [117, 93, 46, 110, 116, 96, 87], ⟨257, true, (136917/1000000)⟩⟩, ⟨.polynomial 85, [63, 92, 96, 51, 30, 95, 77], ⟨157, true, (106881/1000000)⟩⟩, ⟨.polynomial 32, [116, 93, 42, 100, 46, 55, 70], ⟨79, true, (36263/250000)⟩⟩, ⟨.polynomial 86, [104, 93, 22, 56, 103, 94, 68], ⟨379, true, (94397/1000000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (94397/1000000)⟩, ⟨79, true, (36263/250000)⟩, ⟨157, true, (106881/1000000)⟩, ⟨257, true, (136917/1000000)⟩, ⟨56, true, (168063/1000000)⟩, ⟨279, true, (5611/31250)⟩, ⟨578, true, (151983/1000000)⟩, ⟨357, true, (45961/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [14, 55, 98], ⟨14, true, (213037/500000)⟩⟩, ⟨.polynomial 37, [15, 2, 21], ⟨49, true, (87119/200000)⟩⟩, ⟨.polynomial 38, [116, 57, 4], ⟨15, true, (71483/200000)⟩⟩, ⟨.polynomial 39, [117, 4, 60], ⟨59, true, (180807/500000)⟩⟩, ⟨.polynomial 40, [65, 116, 16], ⟨18, true, (179791/500000)⟩⟩, ⟨.polynomial 41, [68, 29, 108], ⟨123, true, (192427/500000)⟩⟩, ⟨.polynomial 42, [116, 115, 17], ⟨245, true, (9737/25000)⟩⟩, ⟨.polynomial 44, [10, 12, 64], ⟨259, true, (440031/1000000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (440031/1000000)⟩, ⟨245, true, (9737/25000)⟩, ⟨123, true, (192427/500000)⟩, ⟨18, true, (179791/500000)⟩, ⟨59, true, (180807/500000)⟩, ⟨15, true, (71483/200000)⟩, ⟨49, true, (87119/200000)⟩, ⟨14, true, (213037/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [32, 116, 20], ⟨128, true, (376279/1000000)⟩⟩, ⟨.polynomial 47, [107, 19, 62], ⟨146, true, (14889/40000)⟩⟩, ⟨.polynomial 48, [108, 27, 23], ⟨148, true, (12883/31250)⟩⟩, ⟨.polynomial 49, [21, 31, 73], ⟨469, true, (184033/500000)⟩⟩, ⟨.polynomial 51, [14, 18, 25], ⟨158, true, (99549/250000)⟩⟩, ⟨.polynomial 87, [51, 49], ⟨234, true, (147453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [107, 23, 129, 131, 128, 21, 114], ⟨567, true, (10331/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [107, 118, 76, 132, 61, 121, 4], ⟨468, true, (86703/500000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (86703/500000)⟩, ⟨567, true, (10331/100000)⟩, ⟨234, true, (147453/1000000)⟩, ⟨158, true, (99549/250000)⟩, ⟨469, true, (184033/500000)⟩, ⟨148, true, (12883/31250)⟩, ⟨146, true, (14889/40000)⟩, ⟨128, true, (376279/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨468, true, (86703/500000)⟩, ⟨567, true, (10331/100000)⟩, ⟨234, true, (147453/1000000)⟩, ⟨158, true, (99549/250000)⟩, ⟨469, true, (184033/500000)⟩, ⟨148, true, (12883/31250)⟩, ⟨146, true, (14889/40000)⟩, ⟨128, true, (376279/1000000)⟩, ⟨259, true, (440031/1000000)⟩, ⟨245, true, (9737/25000)⟩, ⟨123, true, (192427/500000)⟩, ⟨18, true, (179791/500000)⟩, ⟨59, true, (180807/500000)⟩, ⟨15, true, (71483/200000)⟩, ⟨49, true, (87119/200000)⟩, ⟨14, true, (213037/500000)⟩, ⟨379, true, (94397/1000000)⟩, ⟨157, true, (106881/1000000)⟩, ⟨257, true, (136917/1000000)⟩, ⟨56, true, (168063/1000000)⟩, ⟨279, true, (5611/31250)⟩, ⟨578, true, (151983/1000000)⟩, ⟨369, true, (107859/1000000)⟩, ⟨456, true, (5087/25000)⟩, ⟨168, true, (28741/250000)⟩, ⟨178, true, (34833/250000)⟩, ⟨47, true, (8777/50000)⟩, ⟨189, true, (28347/250000)⟩, ⟨149, true, (25117/250000)⟩, ⟨139, true, (127769/1000000)⟩, ⟨129, true, (103041/1000000)⟩, ⟨248, true, (35811/250000)⟩, ⟨389, true, (22511/200000)⟩, ⟨138, true, (3823/31250)⟩, ⟨126, true, (33663/200000)⟩, ⟨29, true, (53159/500000)⟩, ⟨278, true, (40079/125000)⟩, ⟨258, true, (178683/500000)⟩, ⟨247, false, (113063/200000)⟩, ⟨235, true, (188877/500000)⟩, ⟨89, true, (387521/1000000)⟩, ⟨78, true, (334971/1000000)⟩, ⟨249, true, (710413/1000000)⟩, ⟨124, true, (29463/40000)⟩, ⟨367, true, (10441/100000)⟩, ⟨167, true, (32023/250000)⟩, ⟨127, true, (10909/50000)⟩, ⟨17, true, (78767/500000)⟩, ⟨27, true, (129399/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨16, true, (75809/500000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24968151/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 39, 40, 42, 48, 50, 52, 56, 57, 58, 65, 66, 67, 69, 70, 71, 72, 75, 77, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 82, 50, 96, 40, 32, 27], ⟨689, true, (75709/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [74, 80, 48, 27, 96, 86, 34], ⟨378, true, (49919/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 19, 49, 95, 102, 11, 45], ⟨247, true, (46231/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 20, 50, 96, 101, 91, 37], ⟨267, true, (25903/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 21, 51, 97, 98, 27, 10], ⟨467, true, (39679/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 29, 96, 55, 106, 15, 95], ⟨236, true, (64523/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [72, 88, 40, 0, 45, 90], ⟨356, true, (41127/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [73, 89, 41, 1, 44, 90, 10], ⟨568, true, (94963/500000)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (94963/500000)⟩, ⟨356, true, (41127/250000)⟩, ⟨236, true, (64523/500000)⟩, ⟨467, true, (39679/250000)⟩, ⟨267, true, (25903/250000)⟩, ⟨247, true, (46231/125000)⟩, ⟨378, true, (49919/500000)⟩, ⟨689, true, (75709/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [74, 90, 42, 2, 44, 6, 33], ⟨678, true, (8667/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 91, 43, 3, 29, 25, 86], ⟨679, true, (6597/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [59, 54, 6, 4, 40, 39, 87], ⟨169, true, (100883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [76, 34, 99, 100, 110, 26, 24], ⟨16, true, (176597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [77, 35, 100, 101, 47, 26, 24], ⟨69, true, (47027/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [78, 36, 101, 102, 55, 21], ⟨269, true, (40241/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 20, 48, 103, 104, 99, 47], ⟨368, true, (6007/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [79, 94, 61, 12, 79], ⟨127, false, (413647/1000000)⟩⟩]
def state20 : List Endpoint := [⟨127, false, (413647/1000000)⟩, ⟨368, true, (6007/62500)⟩, ⟨269, true, (40241/250000)⟩, ⟨69, true, (47027/250000)⟩, ⟨16, true, (176597/1000000)⟩, ⟨169, true, (100883/1000000)⟩, ⟨679, true, (6597/62500)⟩, ⟨678, true, (8667/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [80, 95, 62, 13, 78, 46], ⟨279, false, (370167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [81, 96, 63, 14, 19, 103], ⟨347, true, (112759/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [82, 97, 64, 15, 108, 103, 51], ⟨378, true, (52689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [83, 98, 65, 16, 28, 100], ⟨457, true, (292/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [84, 99, 66, 17, 51, 25], ⟨478, true, (37831/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [85, 100, 67, 18, 63, 49], ⟨479, true, (117771/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [86, 101, 68, 19, 30, 102, 100], ⟨579, true, (129821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [61, 18, 19, 112, 66, 69], ⟨126, true, (170893/1000000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (170893/1000000)⟩, ⟨579, true, (129821/1000000)⟩, ⟨479, true, (117771/1000000)⟩, ⟨478, true, (37831/200000)⟩, ⟨457, true, (292/3125)⟩, ⟨378, true, (52689/500000)⟩, ⟨347, true, (112759/500000)⟩, ⟨279, false, (370167/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [62, 19, 20, 113, 8, 103], ⟨167, false, (252739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,8, false⟩, [63, 20, 21, 114, 82, 4], ⟨678, false, (398481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [88, 30, 12, 115, 90, 54], ⟨146, false, (61187/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [87, 19, 114, 115, 75, 120, 68], ⟨67, true, (128801/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 73, 23, 107, 128, 127, 126], ⟨27, true, (65969/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [82, 105, 7, 8, 44, 40, 121], ⟨17, true, (183207/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [83, 106, 8, 9, 73, 37, 60], ⟨127, true, (46959/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [84, 107, 9, 10, 37, 55, 20], ⟨167, true, (69889/500000)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (69889/500000)⟩, ⟨127, true, (46959/200000)⟩, ⟨17, true, (183207/1000000)⟩, ⟨27, true, (65969/500000)⟩, ⟨67, true, (128801/1000000)⟩, ⟨146, false, (61187/100000)⟩, ⟨678, false, (398481/1000000)⟩, ⟨167, false, (252739/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨167, true, (69889/500000)⟩, ⟨127, true, (46959/200000)⟩, ⟨17, true, (183207/1000000)⟩, ⟨27, true, (65969/500000)⟩, ⟨67, true, (128801/1000000)⟩, ⟨678, false, (398481/1000000)⟩, ⟨167, false, (252739/1000000)⟩, ⟨126, true, (170893/1000000)⟩, ⟨579, true, (129821/1000000)⟩, ⟨479, true, (117771/1000000)⟩, ⟨478, true, (37831/200000)⟩, ⟨457, true, (292/3125)⟩, ⟨378, true, (52689/500000)⟩, ⟨347, true, (112759/500000)⟩, ⟨279, false, (370167/1000000)⟩, ⟨127, false, (413647/1000000)⟩, ⟨368, true, (6007/62500)⟩, ⟨269, true, (40241/250000)⟩, ⟨69, true, (47027/250000)⟩, ⟨16, true, (176597/1000000)⟩, ⟨679, true, (6597/62500)⟩, ⟨678, true, (8667/62500)⟩, ⟨568, true, (94963/500000)⟩, ⟨356, true, (41127/250000)⟩, ⟨236, true, (64523/500000)⟩, ⟨467, true, (39679/250000)⟩, ⟨267, true, (25903/250000)⟩, ⟨247, true, (46231/125000)⟩, ⟨689, true, (75709/500000)⟩, ⟨468, true, (86703/500000)⟩, ⟨567, true, (10331/100000)⟩, ⟨245, true, (9737/25000)⟩, ⟨379, true, (94397/1000000)⟩, ⟨157, true, (106881/1000000)⟩, ⟨257, true, (136917/1000000)⟩, ⟨56, true, (168063/1000000)⟩, ⟨279, true, (5611/31250)⟩, ⟨578, true, (151983/1000000)⟩, ⟨369, true, (107859/1000000)⟩, ⟨168, true, (28741/250000)⟩, ⟨178, true, (34833/250000)⟩, ⟨47, true, (8777/50000)⟩, ⟨149, true, (25117/250000)⟩, ⟨139, true, (127769/1000000)⟩, ⟨129, true, (103041/1000000)⟩, ⟨248, true, (35811/250000)⟩, ⟨138, true, (3823/31250)⟩, ⟨237, false, (294981/500000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 41, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 65, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [48, 73, 8, 37, 80, 46, 43], ⟨137, true, (184211/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 74, 9, 38, 24, 17, 39], ⟨367, true, (54003/500000)⟩⟩, ⟨.polynomial 54, [28, 2], ⟨124, true, (4689/6250)⟩⟩, ⟨.polynomial 55, [29, 23], ⟨249, true, (358007/500000)⟩⟩, ⟨.polynomial 57, [94, 8, 2], ⟨37, true, (329807/1000000)⟩⟩, ⟨.polynomial 88, [46, 7, 81], ⟨14, true, (451747/1000000)⟩⟩, ⟨.polynomial 58, [95, 92, 35], ⟨48, true, (179703/500000)⟩⟩, ⟨.polynomial 61, [42, 93, 29], ⟨58, true, (450989/1000000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (450989/1000000)⟩, ⟨48, true, (179703/500000)⟩, ⟨14, true, (451747/1000000)⟩, ⟨37, true, (329807/1000000)⟩, ⟨249, true, (358007/500000)⟩, ⟨124, true, (4689/6250)⟩, ⟨367, true, (54003/500000)⟩, ⟨137, true, (184211/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 89, [27, 94, 47], ⟨18, true, (384561/1000000)⟩⟩, ⟨.polynomial 62, [13, 95, 30], ⟨78, true, (360473/1000000)⟩⟩, ⟨.polynomial 63, [96, 28, 38], ⟨89, true, (216263/500000)⟩⟩, ⟨.polynomial 65, [35, 18, 89], ⟨123, true, (392939/1000000)⟩⟩, ⟨.polynomial 66, [36, 38, 10], ⟨237, true, (42583/125000)⟩⟩, ⟨.polynomial 67, [37, 30, 51], ⟨239, true, (397869/1000000)⟩⟩, ⟨.polynomial 68, [75, 15, 90], ⟨247, false, (5487/10000)⟩⟩, ⟨.polynomial 69, [49, 16, 48], ⟨125, true, (478593/1000000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (478593/1000000)⟩, ⟨247, false, (5487/10000)⟩, ⟨239, true, (397869/1000000)⟩, ⟨237, true, (42583/125000)⟩, ⟨123, true, (392939/1000000)⟩, ⟨89, true, (216263/500000)⟩, ⟨78, true, (360473/1000000)⟩, ⟨18, true, (384561/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 70, [99, 98, 38], ⟨258, true, (187963/500000)⟩⟩, ⟨.polynomial 71, [51, 53, 25], ⟨259, true, (44629/100000)⟩⟩, ⟨.polynomial 72, [44, 100, 39], ⟨278, true, (83821/250000)⟩⟩, ⟨.polynomial 73, [101, 36, 47], ⟨289, true, (202691/500000)⟩⟩, ⟨.polynomial 90, [33, 19, 96], ⟨134, true, (502729/1000000)⟩⟩, ⟨.polynomial 1, [34, 53, 30], ⟨349, true, (218843/500000)⟩⟩, ⟨.polynomial 91, [98, 47, 22], ⟨146, true, (195747/500000)⟩⟩, ⟨.polynomial 74, [99, 33, 63], ⟨148, true, (421487/1000000)⟩⟩]
def state25 : List Endpoint := [⟨148, true, (421487/1000000)⟩, ⟨146, true, (195747/500000)⟩, ⟨349, true, (218843/500000)⟩, ⟨134, true, (502729/1000000)⟩, ⟨289, true, (202691/500000)⟩, ⟨278, true, (83821/250000)⟩, ⟨259, true, (44629/100000)⟩, ⟨258, true, (187963/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 75, [34, 33, 97], ⟨489, true, (199963/500000)⟩⟩, ⟨.polynomial 92, [58, 55, 25], ⟨156, true, (349969/1000000)⟩⟩, ⟨.polynomial 2, [120, 70, 119, 22, 87], ⟨29, true, (108771/1000000)⟩⟩, ⟨.polynomial 77, [15, 72, 112, 24, 82], ⟨234, true, (37883/250000)⟩⟩, ⟨.polynomial 78, [25, 54, 112, 29, 13], ⟨126, true, (22683/125000)⟩⟩, ⟨.polynomial 93, [113, 65, 25, 55, 14], ⟨269, true, (82819/500000)⟩⟩, ⟨.polynomial 6, [18, 111, 115, 9, 95], ⟨138, true, (126209/1000000)⟩⟩, ⟨.polynomial 7, [116, 9, 17, 112, 96], ⟨389, true, (117739/1000000)⟩⟩]
def state26 : List Endpoint := [⟨389, true, (117739/1000000)⟩, ⟨138, true, (126209/1000000)⟩, ⟨269, true, (82819/500000)⟩, ⟨126, true, (22683/125000)⟩, ⟨234, true, (37883/250000)⟩, ⟨29, true, (108771/1000000)⟩, ⟨156, true, (349969/1000000)⟩, ⟨489, true, (199963/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 79, [4, 7, 28, 113, 84], ⟨248, true, (77547/500000)⟩⟩, ⟨.polynomial 94, [64, 75, 30, 110, 92], ⟨145, true, (124247/1000000)⟩⟩, ⟨.polynomial 9, [127, 76, 121, 31, 104], ⟨129, true, (105069/1000000)⟩⟩, ⟨.polynomial 95, [23, 109, 0, 34, 50], ⟨139, true, (27027/200000)⟩⟩, ⟨.polynomial 96, [23, 112, 63, 35, 51], ⟨347, true, (241297/1000000)⟩⟩, ⟨.polynomial 97, [64, 111, 73, 113, 52], ⟨479, true, (123521/1000000)⟩⟩, ⟨.polynomial 11, [65, 111, 19, 0, 52], ⟨478, true, (128/625)⟩⟩, ⟨.polynomial 12, [35, 114, 4, 116, 95], ⟨149, true, (10141/100000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (10141/100000)⟩, ⟨478, true, (128/625)⟩, ⟨479, true, (123521/1000000)⟩, ⟨347, true, (241297/1000000)⟩, ⟨139, true, (27027/200000)⟩, ⟨129, true, (105069/1000000)⟩, ⟨145, true, (124247/1000000)⟩, ⟨248, true, (77547/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨149, true, (10141/100000)⟩, ⟨478, true, (128/625)⟩, ⟨479, true, (123521/1000000)⟩, ⟨347, true, (241297/1000000)⟩, ⟨139, true, (27027/200000)⟩, ⟨129, true, (105069/1000000)⟩, ⟨145, true, (124247/1000000)⟩, ⟨248, true, (77547/500000)⟩, ⟨389, true, (117739/1000000)⟩, ⟨138, true, (126209/1000000)⟩, ⟨269, true, (82819/500000)⟩, ⟨126, true, (22683/125000)⟩, ⟨29, true, (108771/1000000)⟩, ⟨156, true, (349969/1000000)⟩, ⟨489, true, (199963/500000)⟩, ⟨148, true, (421487/1000000)⟩, ⟨146, true, (195747/500000)⟩, ⟨134, true, (502729/1000000)⟩, ⟨289, true, (202691/500000)⟩, ⟨278, true, (83821/250000)⟩, ⟨259, true, (44629/100000)⟩, ⟨258, true, (187963/500000)⟩, ⟨125, true, (478593/1000000)⟩, ⟨247, false, (5487/10000)⟩, ⟨89, true, (216263/500000)⟩, ⟨78, true, (360473/1000000)⟩, ⟨18, true, (384561/1000000)⟩, ⟨58, true, (450989/1000000)⟩, ⟨48, true, (179703/500000)⟩, ⟨14, true, (451747/1000000)⟩, ⟨37, true, (329807/1000000)⟩, ⟨249, true, (358007/500000)⟩, ⟨124, true, (4689/6250)⟩, ⟨367, true, (54003/500000)⟩, ⟨137, true, (184211/1000000)⟩, ⟨167, true, (69889/500000)⟩, ⟨127, true, (46959/200000)⟩, ⟨17, true, (183207/1000000)⟩, ⟨27, true, (65969/500000)⟩, ⟨678, false, (398481/1000000)⟩, ⟨167, false, (252739/1000000)⟩, ⟨579, true, (129821/1000000)⟩, ⟨457, true, (292/3125)⟩, ⟨378, true, (52689/500000)⟩, ⟨279, false, (370167/1000000)⟩, ⟨368, true, (6007/62500)⟩, ⟨16, true, (176597/1000000)⟩, ⟨568, true, (94963/500000)⟩, ⟨236, true, (64523/500000)⟩, ⟨247, true, (46231/125000)⟩, ⟨245, true, (9737/25000)⟩, ⟨157, true, (106881/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨158, false, (10237049571/12600200000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 51, 52, 54, 56, 59, 62, 64, 67, 71, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 80, [5, 78, 18, 79, 44], ⟨189, true, (32061/250000)⟩⟩, ⟨.polynomial 81, [51, 38, 7, 39, 33, 93, 64], ⟨47, true, (192077/1000000)⟩⟩, ⟨.polynomial 82, [80, 34, 1, 51, 81, 9, 66], ⟨178, true, (75087/500000)⟩⟩, ⟨.polynomial 18, [86, 24, 48, 25, 12, 90, 72], ⟨168, true, (24621/200000)⟩⟩, ⟨.polynomial 98, [90, 14, 18, 52, 12, 92, 61], ⟨268, true, (47533/500000)⟩⟩, ⟨.polynomial 22, [55, 88, 92, 22, 93, 90, 73], ⟨456, true, (205917/1000000)⟩⟩, ⟨.polynomial 83, [38, 51, 21, 54, 13, 89, 66], ⟨346, true, (847/5000)⟩⟩, ⟨.polynomial 24, [7, 55, 12, 0, 38, 90, 73], ⟨369, true, (111209/1000000)⟩⟩]
def state28 : List Endpoint := [⟨369, true, (111209/1000000)⟩, ⟨346, true, (847/5000)⟩, ⟨456, true, (205917/1000000)⟩, ⟨268, true, (47533/500000)⟩, ⟨168, true, (24621/200000)⟩, ⟨178, true, (75087/500000)⟩, ⟨47, true, (192077/1000000)⟩, ⟨189, true, (32061/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [103, 89, 100, 25, 38, 14, 83], ⟨357, true, (46881/250000)⟩⟩, ⟨.polynomial 26, [101, 24, 34, 15, 36, 90, 84], ⟨578, true, (167237/1000000)⟩⟩, ⟨.polynomial 27, [29, 10, 88, 42, 28, 91, 66], ⟨279, true, (187883/1000000)⟩⟩, ⟨.polynomial 99, [109, 24, 40, 98, 108, 5, 77], ⟨56, true, (181181/1000000)⟩⟩, ⟨.polynomial 28, [110, 63, 44, 104, 109, 54, 87], ⟨257, true, (143803/1000000)⟩⟩, ⟨.polynomial 85, [63, 92, 95, 49, 33, 94, 77], ⟨157, true, (113591/1000000)⟩⟩, ⟨.polynomial 100, [43, 92, 40, 16, 42, 93, 70], ⟨79, true, (163267/1000000)⟩⟩, ⟨.polynomial 86, [100, 93, 24, 56, 99, 94, 69], ⟨379, true, (47979/500000)⟩⟩]
def state29 : List Endpoint := [⟨379, true, (47979/500000)⟩, ⟨79, true, (163267/1000000)⟩, ⟨157, true, (113591/1000000)⟩, ⟨257, true, (143803/1000000)⟩, ⟨56, true, (181181/1000000)⟩, ⟨279, true, (187883/1000000)⟩, ⟨578, true, (167237/1000000)⟩, ⟨357, true, (46881/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [14, 53, 97], ⟨14, true, (117071/250000)⟩⟩, ⟨.polynomial 37, [15, 2, 19], ⟨49, true, (95773/200000)⟩⟩, ⟨.polynomial 38, [110, 55, 4], ⟨15, true, (194899/500000)⟩⟩, ⟨.polynomial 39, [111, 4, 60], ⟨59, true, (48261/125000)⟩⟩, ⟨.polynomial 40, [66, 110, 16], ⟨18, true, (196351/500000)⟩⟩, ⟨.polynomial 41, [69, 32, 104], ⟨123, true, (40351/100000)⟩⟩, ⟨.polynomial 42, [110, 109, 16], ⟨245, true, (391917/1000000)⟩⟩, ⟨.polynomial 101, [89, 111, 34], ⟨146, false, (602031/1000000)⟩⟩]
def state30 : List Endpoint := [⟨146, false, (602031/1000000)⟩, ⟨245, true, (391917/1000000)⟩, ⟨123, true, (40351/100000)⟩, ⟨18, true, (196351/500000)⟩, ⟨59, true, (48261/125000)⟩, ⟨15, true, (194899/500000)⟩, ⟨49, true, (95773/200000)⟩, ⟨14, true, (117071/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 43, [111, 19, 71], ⟨258, true, (47249/125000)⟩⟩, ⟨.polynomial 44, [12, 14, 66], ⟨259, true, (461507/1000000)⟩⟩, ⟨.polynomial 45, [37, 21, 22], ⟨128, true, (79927/200000)⟩⟩, ⟨.polynomial 102, [30, 11, 29], ⟨349, true, (57597/125000)⟩⟩, ⟨.polynomial 48, [109, 29, 25], ⟨148, true, (223987/500000)⟩⟩, ⟨.polynomial 51, [15, 19, 26], ⟨158, true, (215501/500000)⟩⟩, ⟨.polynomial 103, [1, 6], ⟨468, true, (184343/1000000)⟩⟩, ⟨.polynomial 104, [71, 70], ⟨168, false, (207001/500000)⟩⟩]
def state31 : List Endpoint := [⟨168, false, (207001/500000)⟩, ⟨468, true, (184343/1000000)⟩, ⟨158, true, (215501/500000)⟩, ⟨148, true, (223987/500000)⟩, ⟨349, true, (57597/125000)⟩, ⟨128, true, (79927/200000)⟩, ⟨259, true, (461507/1000000)⟩, ⟨258, true, (47249/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 105, [38], ⟨134, false, (875753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [110, 26, 126, 127, 125, 24, 75], ⟨567, true, (51889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [110, 117, 80, 128, 59, 77, 31], ⟨678, true, (36909/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [111, 118, 81, 129, 59, 43, 34], ⟨689, true, (20447/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [109, 22, 73, 128, 134, 13, 68], ⟨247, true, (376747/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [110, 23, 74, 129, 133, 124, 48], ⟨267, true, (21093/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [111, 24, 75, 130, 131, 32, 54], ⟨467, true, (33281/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [110, 35, 129, 85, 138, 17, 128], ⟨236, true, (2627/20000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (2627/20000)⟩, ⟨467, true, (33281/200000)⟩, ⟨267, true, (21093/200000)⟩, ⟨247, true, (376747/1000000)⟩, ⟨689, true, (20447/125000)⟩, ⟨678, true, (36909/250000)⟩, ⟨567, true, (51889/500000)⟩, ⟨134, false, (875753/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨236, true, (2627/20000)⟩, ⟨467, true, (33281/200000)⟩, ⟨267, true, (21093/200000)⟩, ⟨247, true, (376747/1000000)⟩, ⟨689, true, (20447/125000)⟩, ⟨678, true, (36909/250000)⟩, ⟨567, true, (51889/500000)⟩, ⟨134, false, (875753/1000000)⟩, ⟨168, false, (207001/500000)⟩, ⟨468, true, (184343/1000000)⟩, ⟨158, true, (215501/500000)⟩, ⟨148, true, (223987/500000)⟩, ⟨349, true, (57597/125000)⟩, ⟨128, true, (79927/200000)⟩, ⟨259, true, (461507/1000000)⟩, ⟨258, true, (47249/125000)⟩, ⟨146, false, (602031/1000000)⟩, ⟨245, true, (391917/1000000)⟩, ⟨18, true, (196351/500000)⟩, ⟨59, true, (48261/125000)⟩, ⟨15, true, (194899/500000)⟩, ⟨49, true, (95773/200000)⟩, ⟨14, true, (117071/250000)⟩, ⟨379, true, (47979/500000)⟩, ⟨157, true, (113591/1000000)⟩, ⟨257, true, (143803/1000000)⟩, ⟨56, true, (181181/1000000)⟩, ⟨279, true, (187883/1000000)⟩, ⟨578, true, (167237/1000000)⟩, ⟨369, true, (111209/1000000)⟩, ⟨346, true, (847/5000)⟩, ⟨456, true, (205917/1000000)⟩, ⟨268, true, (47533/500000)⟩, ⟨168, true, (24621/200000)⟩, ⟨178, true, (75087/500000)⟩, ⟨47, true, (192077/1000000)⟩, ⟨149, true, (10141/100000)⟩, ⟨479, true, (123521/1000000)⟩, ⟨347, true, (241297/1000000)⟩, ⟨139, true, (27027/200000)⟩, ⟨129, true, (105069/1000000)⟩, ⟨248, true, (77547/500000)⟩, ⟨138, true, (126209/1000000)⟩, ⟨126, true, (22683/125000)⟩, ⟨29, true, (108771/1000000)⟩, ⟨146, true, (195747/500000)⟩, ⟨247, false, (5487/10000)⟩, ⟨78, true, (360473/1000000)⟩, ⟨249, true, (358007/500000)⟩, ⟨124, true, (4689/6250)⟩, ⟨367, true, (54003/500000)⟩, ⟨137, true, (184211/1000000)⟩, ⟨167, true, (69889/500000)⟩, ⟨127, true, (46959/200000)⟩, ⟨27, true, (65969/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43, 44, 45, 47, 49, 51, 52, 56, 63, 65, 71, 72, 73, 74, 75, 76, 78, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [70, 85, 43, 0, 15, 86, 10], ⟨568, true, (200427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 86, 44, 1, 28, 24, 82], ⟨679, true, (107183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [57, 52, 4, 2, 42, 41, 83], ⟨169, true, (102741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [72, 34, 92, 93, 102, 25, 23], ⟨16, true, (93517/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [73, 35, 93, 94, 48, 25, 23], ⟨69, true, (199353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 50, 48, 95, 96, 93, 47], ⟨368, true, (96523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [74, 89, 59, 9, 74], ⟨127, false, (101687/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [75, 90, 60, 10, 73, 47], ⟨279, false, (72317/200000)⟩⟩]
def state33 : List Endpoint := [⟨279, false, (72317/200000)⟩, ⟨127, false, (101687/250000)⟩, ⟨368, true, (96523/1000000)⟩, ⟨69, true, (199353/1000000)⟩, ⟨16, true, (93517/500000)⟩, ⟨169, true, (102741/1000000)⟩, ⟨679, true, (107183/1000000)⟩, ⟨568, true, (200427/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [76, 91, 61, 11, 99, 96, 50], ⟨378, true, (53637/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [77, 92, 62, 12, 50, 20], ⟨478, true, (20901/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 93, 63, 13, 24, 94, 92], ⟨579, true, (1321/10000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [57, 12, 13, 101, 60, 64], ⟨126, true, (91999/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [58, 13, 14, 102, 60, 39], ⟨269, true, (42367/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [59, 14, 15, 103, 6, 96], ⟨167, false, (30219/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,8, false⟩, [60, 15, 16, 104, 75, 4], ⟨678, false, (383739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [81, 52, 42, 18, 32, 99], ⟨457, true, (19041/200000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (19041/200000)⟩, ⟨678, false, (383739/1000000)⟩, ⟨167, false, (30219/125000)⟩, ⟨269, true, (42367/250000)⟩, ⟨126, true, (91999/500000)⟩, ⟨579, true, (1321/10000)⟩, ⟨478, true, (20901/100000)⟩, ⟨378, true, (53637/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [80, 15, 48, 105, 70, 110, 63], ⟨67, true, (33193/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, true⟩, [24, 100, 68, 55, 89, 87], ⟨237, false, (589903/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [34, 70, 19, 101, 118, 117, 116], ⟨27, true, (17023/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [76, 99, 56, 9, 41, 37, 112], ⟨17, true, (98509/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [77, 100, 57, 10, 69, 33, 60], ⟨127, true, (24447/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [78, 101, 58, 11, 51, 15, 50], ⟨367, true, (27691/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [79, 102, 59, 12, 67, 55, 19], ⟨167, true, (145217/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [79, 103, 12, 51, 110, 65, 62], ⟨137, true, (47133/250000)⟩⟩]
def state35 : List Endpoint := [⟨137, true, (47133/250000)⟩, ⟨167, true, (145217/1000000)⟩, ⟨367, true, (27691/250000)⟩, ⟨127, true, (24447/100000)⟩, ⟨17, true, (98509/500000)⟩, ⟨27, true, (17023/125000)⟩, ⟨237, false, (589903/1000000)⟩, ⟨67, true, (33193/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [26, 1], ⟨124, true, (189383/250000)⟩⟩, ⟨.polynomial 55, [27, 23], ⟨249, true, (359749/500000)⟩⟩, ⟨.polynomial 57, [122, 9, 4], ⟨37, true, (42067/125000)⟩⟩, ⟨.polynomial 88, [62, 7, 110], ⟨14, true, (96419/200000)⟩⟩, ⟨.polynomial 58, [123, 120, 37], ⟨48, true, (370343/1000000)⟩⟩, ⟨.polynomial 61, [55, 121, 28], ⟨58, true, (29663/62500)⟩⟩, ⟨.polynomial 89, [26, 122, 63], ⟨18, true, (403139/1000000)⟩⟩, ⟨.polynomial 62, [14, 123, 36], ⟨78, true, (11669/31250)⟩⟩]
def state36 : List Endpoint := [⟨78, true, (11669/31250)⟩, ⟨18, true, (403139/1000000)⟩, ⟨58, true, (29663/62500)⟩, ⟨48, true, (370343/1000000)⟩, ⟨14, true, (96419/200000)⟩, ⟨37, true, (42067/125000)⟩, ⟨249, true, (359749/500000)⟩, ⟨124, true, (189383/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨78, true, (11669/31250)⟩, ⟨18, true, (403139/1000000)⟩, ⟨58, true, (29663/62500)⟩, ⟨48, true, (370343/1000000)⟩, ⟨14, true, (96419/200000)⟩, ⟨37, true, (42067/125000)⟩, ⟨249, true, (359749/500000)⟩, ⟨124, true, (189383/250000)⟩, ⟨137, true, (47133/250000)⟩, ⟨167, true, (145217/1000000)⟩, ⟨367, true, (27691/250000)⟩, ⟨127, true, (24447/100000)⟩, ⟨17, true, (98509/500000)⟩, ⟨27, true, (17023/125000)⟩, ⟨237, false, (589903/1000000)⟩, ⟨457, true, (19041/200000)⟩, ⟨678, false, (383739/1000000)⟩, ⟨167, false, (30219/125000)⟩, ⟨269, true, (42367/250000)⟩, ⟨126, true, (91999/500000)⟩, ⟨579, true, (1321/10000)⟩, ⟨478, true, (20901/100000)⟩, ⟨378, true, (53637/500000)⟩, ⟨279, false, (72317/200000)⟩, ⟨127, false, (101687/250000)⟩, ⟨368, true, (96523/1000000)⟩, ⟨69, true, (199353/1000000)⟩, ⟨16, true, (93517/500000)⟩, ⟨568, true, (200427/1000000)⟩, ⟨236, true, (2627/20000)⟩, ⟨467, true, (33281/200000)⟩, ⟨267, true, (21093/200000)⟩, ⟨247, true, (376747/1000000)⟩, ⟨689, true, (20447/125000)⟩, ⟨678, true, (36909/250000)⟩, ⟨567, true, (51889/500000)⟩, ⟨134, false, (875753/1000000)⟩, ⟨168, false, (207001/500000)⟩, ⟨349, true, (57597/125000)⟩, ⟨245, true, (391917/1000000)⟩, ⟨157, true, (113591/1000000)⟩, ⟨257, true, (143803/1000000)⟩, ⟨279, true, (187883/1000000)⟩, ⟨369, true, (111209/1000000)⟩, ⟨268, true, (47533/500000)⟩, ⟨178, true, (75087/500000)⟩, ⟨149, true, (10141/100000)⟩, ⟨479, true, (123521/1000000)⟩, ⟨347, true, (241297/1000000)⟩, ⟨129, true, (105069/1000000)⟩, ⟨248, true, (77547/500000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 49, 56, 57, 59, 61, 64, 66, 68, 69, 70, 72, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 63, [87, 26, 33], ⟨89, true, (455929/1000000)⟩⟩, ⟨.polynomial 65, [30, 20, 81], ⟨123, true, (102087/250000)⟩⟩, ⟨.polynomial 66, [31, 33, 12], ⟨237, true, (347579/1000000)⟩⟩, ⟨.polynomial 67, [32, 21, 46], ⟨239, true, (412027/1000000)⟩⟩, ⟨.polynomial 68, [67, 15, 82], ⟨247, false, (21561/40000)⟩⟩, ⟨.polynomial 69, [46, 16, 45], ⟨125, true, (62733/125000)⟩⟩, ⟨.polynomial 70, [90, 50, 34], ⟨258, true, (388493/1000000)⟩⟩, ⟨.polynomial 71, [48, 49, 27], ⟨259, true, (231893/500000)⟩⟩]
def state37 : List Endpoint := [⟨259, true, (231893/500000)⟩, ⟨258, true, (388493/1000000)⟩, ⟨125, true, (62733/125000)⟩, ⟨247, false, (21561/40000)⟩, ⟨239, true, (412027/1000000)⟩, ⟨237, true, (347579/1000000)⟩, ⟨123, true, (102087/250000)⟩, ⟨89, true, (455929/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 72, [39, 52, 42], ⟨278, true, (348167/1000000)⟩⟩, ⟨.polynomial 73, [53, 27, 42], ⟨289, true, (42811/100000)⟩⟩, ⟨.polynomial 90, [58, 18, 88], ⟨134, true, (522829/1000000)⟩⟩, ⟨.polynomial 91, [89, 41, 20], ⟨146, true, (202311/500000)⟩⟩, ⟨.polynomial 74, [90, 33, 57], ⟨148, true, (56523/125000)⟩⟩, ⟨.polynomial 75, [34, 60, 88], ⟨489, true, (425531/1000000)⟩⟩, ⟨.polynomial 92, [54, 49, 23], ⟨156, true, (181293/500000)⟩⟩, ⟨.polynomial 2, [110, 64, 109, 21, 78], ⟨29, true, (54893/500000)⟩⟩]
def state38 : List Endpoint := [⟨29, true, (54893/500000)⟩, ⟨156, true, (181293/500000)⟩, ⟨489, true, (425531/1000000)⟩, ⟨148, true, (56523/125000)⟩, ⟨146, true, (202311/500000)⟩, ⟨134, true, (522829/1000000)⟩, ⟨289, true, (42811/100000)⟩, ⟨278, true, (348167/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 77, [14, 66, 102, 23, 73], ⟨234, true, (80409/500000)⟩⟩, ⟨.polynomial 78, [24, 48, 102, 28, 12], ⟨126, true, (190397/1000000)⟩⟩, ⟨.polynomial 6, [16, 101, 104, 7, 85], ⟨138, true, (131213/1000000)⟩⟩, ⟨.polynomial 7, [105, 57, 15, 102, 86], ⟨389, true, (122987/1000000)⟩⟩, ⟨.polynomial 79, [3, 6, 26, 103, 74], ⟨248, true, (82519/500000)⟩⟩, ⟨.polynomial 94, [60, 67, 28, 100, 82], ⟨145, true, (62861/500000)⟩⟩, ⟨.polynomial 9, [116, 68, 110, 29, 94], ⟨129, true, (53043/500000)⟩⟩, ⟨.polynomial 95, [21, 99, 0, 31, 47], ⟨139, true, (142537/1000000)⟩⟩]
def state39 : List Endpoint := [⟨139, true, (142537/1000000)⟩, ⟨129, true, (53043/500000)⟩, ⟨145, true, (62861/500000)⟩, ⟨248, true, (82519/500000)⟩, ⟨389, true, (122987/1000000)⟩, ⟨138, true, (131213/1000000)⟩, ⟨126, true, (190397/1000000)⟩, ⟨234, true, (80409/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 106, [31, 101, 1, 2, 84], ⟨149, true, (102169/1000000)⟩⟩, ⟨.polynomial 96, [22, 103, 57, 33, 49], ⟨347, true, (254097/1000000)⟩⟩, ⟨.polynomial 97, [58, 102, 68, 104, 50], ⟨479, true, (64549/500000)⟩⟩, ⟨.polynomial 11, [59, 102, 18, 0, 50], ⟨478, true, (221207/1000000)⟩⟩, ⟨.polynomial 80, [5, 103, 18, 104, 51], ⟨189, true, (27479/200000)⟩⟩, ⟨.polynomial 81, [68, 41, 7, 42, 36, 118, 89], ⟨47, true, (200937/1000000)⟩⟩, ⟨.polynomial 82, [105, 37, 1, 62, 106, 9, 91], ⟨178, true, (31389/200000)⟩⟩, ⟨.polynomial 18, [111, 24, 56, 25, 12, 115, 97], ⟨168, true, (3213/25000)⟩⟩]
def state40 : List Endpoint := [⟨168, true, (3213/25000)⟩, ⟨178, true, (31389/200000)⟩, ⟨47, true, (200937/1000000)⟩, ⟨189, true, (27479/200000)⟩, ⟨478, true, (221207/1000000)⟩, ⟨479, true, (64549/500000)⟩, ⟨347, true, (254097/1000000)⟩, ⟨149, true, (102169/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 107, [19, 61, 13, 117, 115, 14, 68], ⟨268, true, (50987/500000)⟩⟩, ⟨.polynomial 22, [72, 113, 117, 22, 118, 115, 98], ⟨456, true, (209093/1000000)⟩⟩, ⟨.polynomial 83, [41, 59, 21, 63, 13, 114, 91], ⟨346, true, (88871/500000)⟩⟩, ⟨.polynomial 24, [10, 64, 12, 0, 41, 115, 98], ⟨369, true, (22633/200000)⟩⟩, ⟨.polynomial 25, [128, 114, 125, 25, 41, 14, 108], ⟨357, true, (5993/31250)⟩⟩, ⟨.polynomial 26, [126, 24, 37, 15, 39, 115, 109], ⟨578, true, (176811/1000000)⟩⟩, ⟨.polynomial 27, [29, 13, 113, 45, 28, 116, 91], ⟨279, true, (193677/1000000)⟩⟩, ⟨.polynomial 99, [134, 24, 43, 123, 133, 5, 102], ⟨56, true, (94377/500000)⟩⟩]
def state41 : List Endpoint := [⟨56, true, (94377/500000)⟩, ⟨279, true, (193677/1000000)⟩, ⟨578, true, (176811/1000000)⟩, ⟨357, true, (5993/31250)⟩, ⟨369, true, (22633/200000)⟩, ⟨346, true, (88871/500000)⟩, ⟨456, true, (209093/1000000)⟩, ⟨268, true, (50987/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨56, true, (94377/500000)⟩, ⟨279, true, (193677/1000000)⟩, ⟨578, true, (176811/1000000)⟩, ⟨357, true, (5993/31250)⟩, ⟨369, true, (22633/200000)⟩, ⟨346, true, (88871/500000)⟩, ⟨456, true, (209093/1000000)⟩, ⟨268, true, (50987/500000)⟩, ⟨168, true, (3213/25000)⟩, ⟨178, true, (31389/200000)⟩, ⟨47, true, (200937/1000000)⟩, ⟨189, true, (27479/200000)⟩, ⟨478, true, (221207/1000000)⟩, ⟨479, true, (64549/500000)⟩, ⟨347, true, (254097/1000000)⟩, ⟨149, true, (102169/1000000)⟩, ⟨139, true, (142537/1000000)⟩, ⟨129, true, (53043/500000)⟩, ⟨145, true, (62861/500000)⟩, ⟨248, true, (82519/500000)⟩, ⟨389, true, (122987/1000000)⟩, ⟨138, true, (131213/1000000)⟩, ⟨126, true, (190397/1000000)⟩, ⟨29, true, (54893/500000)⟩, ⟨146, true, (202311/500000)⟩, ⟨134, true, (522829/1000000)⟩, ⟨259, true, (231893/500000)⟩, ⟨247, false, (21561/40000)⟩, ⟨89, true, (455929/1000000)⟩, ⟨78, true, (11669/31250)⟩, ⟨18, true, (403139/1000000)⟩, ⟨48, true, (370343/1000000)⟩, ⟨14, true, (96419/200000)⟩, ⟨249, true, (359749/500000)⟩, ⟨124, true, (189383/250000)⟩, ⟨137, true, (47133/250000)⟩, ⟨167, true, (145217/1000000)⟩, ⟨367, true, (27691/250000)⟩, ⟨127, true, (24447/100000)⟩, ⟨17, true, (98509/500000)⟩, ⟨27, true, (17023/125000)⟩, ⟨237, false, (589903/1000000)⟩, ⟨457, true, (19041/200000)⟩, ⟨678, false, (383739/1000000)⟩, ⟨167, false, (30219/125000)⟩, ⟨579, true, (1321/10000)⟩, ⟨378, true, (53637/500000)⟩, ⟨16, true, (93517/500000)⟩, ⟨568, true, (200427/1000000)⟩, ⟨236, true, (2627/20000)⟩, ⟨267, true, (21093/200000)⟩, ⟨678, true, (36909/250000)⟩, ⟨168, false, (207001/500000)⟩, ⟨245, true, (391917/1000000)⟩, ⟨157, true, (113591/1000000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 28, 29, 32, 35, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 62, 67, 68, 69, 71, 74, 77, 79, 80, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [99, 54, 34, 93, 98, 42, 76], ⟨257, true, (147407/1000000)⟩⟩, ⟨.polynomial 108, [88, 23, 20, 85, 91, 25, 53], ⟨234, true, (10671/62500)⟩⟩, ⟨.polynomial 85, [55, 82, 85, 40, 28, 84, 67], ⟨157, true, (116733/1000000)⟩⟩, ⟨.polynomial 100, [35, 82, 33, 16, 34, 83, 60], ⟨79, true, (109/625)⟩⟩, ⟨.polynomial 109, [29, 83, 25, 17, 91, 84, 61], ⟨379, true, (19711/200000)⟩⟩, ⟨.polynomial 35, [15, 44, 87], ⟨14, true, (98191/200000)⟩⟩, ⟨.polynomial 37, [16, 2, 19], ⟨49, true, (100887/200000)⟩⟩, ⟨.polynomial 38, [100, 46, 4], ⟨15, true, (406751/1000000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (406751/1000000)⟩, ⟨49, true, (100887/200000)⟩, ⟨14, true, (98191/200000)⟩, ⟨379, true, (19711/200000)⟩, ⟨79, true, (109/625)⟩, ⟨157, true, (116733/1000000)⟩, ⟨234, true, (10671/62500)⟩, ⟨257, true, (147407/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 39, [101, 4, 53], ⟨59, true, (799/2000)⟩⟩, ⟨.polynomial 40, [56, 100, 17], ⟨18, true, (204277/500000)⟩⟩, ⟨.polynomial 41, [59, 32, 94], ⟨123, true, (414747/1000000)⟩⟩, ⟨.polynomial 42, [100, 99, 17], ⟨245, true, (395093/1000000)⟩⟩, ⟨.polynomial 101, [79, 101, 34], ⟨146, false, (296549/500000)⟩⟩, ⟨.polynomial 43, [101, 20, 61], ⟨258, true, (395401/1000000)⟩⟩, ⟨.polynomial 44, [13, 15, 59], ⟨259, true, (14787/31250)⟩⟩, ⟨.polynomial 45, [37, 22, 23], ⟨128, true, (420891/1000000)⟩⟩]
def state43 : List Endpoint := [⟨128, true, (420891/1000000)⟩, ⟨259, true, (14787/31250)⟩, ⟨258, true, (395401/1000000)⟩, ⟨146, false, (296549/500000)⟩, ⟨245, true, (395093/1000000)⟩, ⟨123, true, (414747/1000000)⟩, ⟨18, true, (204277/500000)⟩, ⟨59, true, (799/2000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 110, [66, 23, 67], ⟨278, true, (14203/40000)⟩⟩, ⟨.polynomial 102, [31, 12, 30], ⟨349, true, (1927/4000)⟩⟩, ⟨.polynomial 48, [100, 30, 27], ⟨148, true, (29447/62500)⟩⟩, ⟨.polynomial 51, [16, 21, 28], ⟨158, true, (450489/1000000)⟩⟩, ⟨.polynomial 104, [64, 63], ⟨168, false, (386873/1000000)⟩⟩, ⟨.polynomial 105, [39], ⟨134, false, (437139/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [100, 27, 116, 117, 115, 25, 64], ⟨567, true, (104461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [100, 107, 70, 118, 51, 43, 34], ⟨689, true, (42983/250000)⟩⟩]
def state44 : List Endpoint := [⟨689, true, (42983/250000)⟩, ⟨567, true, (104461/1000000)⟩, ⟨134, false, (437139/500000)⟩, ⟨168, false, (386873/1000000)⟩, ⟨158, true, (450489/1000000)⟩, ⟨148, true, (29447/62500)⟩, ⟨349, true, (1927/4000)⟩, ⟨278, true, (14203/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [98, 21, 63, 117, 123, 12, 58], ⟨247, true, (190543/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [99, 22, 64, 118, 122, 113, 47], ⟨267, true, (26681/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [100, 23, 65, 119, 120, 32, 50], ⟨467, true, (85783/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [99, 35, 118, 74, 127, 16, 117], ⟨236, true, (66369/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [97, 112, 50, 0, 14, 113, 8], ⟨568, true, (20751/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [98, 113, 51, 1, 12, 75, 38], ⟨678, true, (152181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [99, 114, 52, 2, 31, 25, 110], ⟨679, true, (108789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [72, 68, 5, 3, 48, 47, 111], ⟨169, true, (104419/1000000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (104419/1000000)⟩, ⟨679, true, (108789/1000000)⟩, ⟨678, true, (152181/1000000)⟩, ⟨568, true, (20751/100000)⟩, ⟨236, true, (66369/500000)⟩, ⟨467, true, (85783/500000)⟩, ⟨267, true, (26681/250000)⟩, ⟨247, true, (190543/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨169, true, (104419/1000000)⟩, ⟨679, true, (108789/1000000)⟩, ⟨678, true, (152181/1000000)⟩, ⟨568, true, (20751/100000)⟩, ⟨236, true, (66369/500000)⟩, ⟨467, true, (85783/500000)⟩, ⟨267, true, (26681/250000)⟩, ⟨247, true, (190543/500000)⟩, ⟨689, true, (42983/250000)⟩, ⟨567, true, (104461/1000000)⟩, ⟨134, false, (437139/500000)⟩, ⟨168, false, (386873/1000000)⟩, ⟨148, true, (29447/62500)⟩, ⟨349, true, (1927/4000)⟩, ⟨128, true, (420891/1000000)⟩, ⟨259, true, (14787/31250)⟩, ⟨146, false, (296549/500000)⟩, ⟨245, true, (395093/1000000)⟩, ⟨18, true, (204277/500000)⟩, ⟨59, true, (799/2000)⟩, ⟨15, true, (406751/1000000)⟩, ⟨49, true, (100887/200000)⟩, ⟨14, true, (98191/200000)⟩, ⟨157, true, (116733/1000000)⟩, ⟨234, true, (10671/62500)⟩, ⟨257, true, (147407/1000000)⟩, ⟨56, true, (94377/500000)⟩, ⟨279, true, (193677/1000000)⟩, ⟨578, true, (176811/1000000)⟩, ⟨369, true, (22633/200000)⟩, ⟨346, true, (88871/500000)⟩, ⟨456, true, (209093/1000000)⟩, ⟨268, true, (50987/500000)⟩, ⟨168, true, (3213/25000)⟩, ⟨178, true, (31389/200000)⟩, ⟨47, true, (200937/1000000)⟩, ⟨479, true, (64549/500000)⟩, ⟨347, true, (254097/1000000)⟩, ⟨149, true, (102169/1000000)⟩, ⟨139, true, (142537/1000000)⟩, ⟨129, true, (53043/500000)⟩, ⟨248, true, (82519/500000)⟩, ⟨138, true, (131213/1000000)⟩, ⟨126, true, (190397/1000000)⟩, ⟨29, true, (54893/500000)⟩, ⟨146, true, (202311/500000)⟩, ⟨247, false, (21561/40000)⟩, ⟨78, true, (11669/31250)⟩, ⟨249, true, (359749/500000)⟩, ⟨124, true, (189383/250000)⟩, ⟨137, true, (47133/250000)⟩, ⟨167, true, (145217/1000000)⟩, ⟨127, true, (24447/100000)⟩, ⟨27, true, (17023/125000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (8341833999533/12550000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56, 59, 61, 65, 66, 67, 68, 70, 72, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 31, 87, 88, 97, 22, 20], ⟨16, true, (96289/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [68, 32, 88, 89, 45, 22, 20], ⟨69, true, (102769/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 47, 45, 90, 91, 88, 44], ⟨368, true, (48527/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [69, 84, 55, 10, 69], ⟨127, false, (402409/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [70, 85, 56, 11, 68, 44], ⟨279, false, (89071/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [71, 86, 57, 12, 94, 91, 47], ⟨378, true, (54807/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [72, 87, 58, 13, 47, 18], ⟨478, true, (5559/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 88, 59, 14, 22, 89, 87], ⟨579, true, (133339/1000000)⟩⟩]
def state46 : List Endpoint := [⟨579, true, (133339/1000000)⟩, ⟨478, true, (5559/25000)⟩, ⟨378, true, (54807/500000)⟩, ⟨279, false, (89071/250000)⟩, ⟨127, false, (402409/1000000)⟩, ⟨368, true, (48527/500000)⟩, ⟨69, true, (102769/500000)⟩, ⟨16, true, (96289/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [54, 13, 14, 96, 57, 60], ⟨126, true, (96083/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [55, 14, 15, 97, 57, 36], ⟨269, true, (2748/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [56, 15, 16, 98, 6, 91], ⟨167, false, (58723/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,8, false⟩, [57, 16, 17, 99, 70, 4], ⟨678, false, (46753/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [76, 48, 39, 19, 29, 94], ⟨457, true, (98627/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [75, 16, 45, 100, 66, 105, 60], ⟨67, true, (33911/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, true⟩, [24, 95, 64, 51, 84, 82], ⟨237, false, (117957/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [31, 66, 20, 96, 113, 112, 111], ⟨27, true, (138541/1000000)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (138541/1000000)⟩, ⟨237, false, (117957/200000)⟩, ⟨67, true, (33911/250000)⟩, ⟨457, true, (98627/1000000)⟩, ⟨678, false, (46753/125000)⟩, ⟨167, false, (58723/250000)⟩, ⟨269, true, (2748/15625)⟩, ⟨126, true, (96083/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [71, 94, 52, 9, 38, 34, 107], ⟨17, true, (51361/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [72, 95, 53, 10, 66, 31, 57], ⟨127, true, (126243/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [73, 96, 54, 11, 48, 15, 47], ⟨367, true, (1767/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [74, 97, 55, 12, 64, 52, 19], ⟨167, true, (149297/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 98, 12, 48, 105, 62, 59], ⟨137, true, (193601/1000000)⟩⟩, ⟨.polynomial 54, [27, 1], ⟨124, true, (762871/1000000)⟩⟩, ⟨.polynomial 55, [28, 23], ⟨249, true, (722363/1000000)⟩⟩, ⟨.polynomial 57, [117, 9, 4], ⟨37, true, (85433/250000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (85433/250000)⟩, ⟨249, true, (722363/1000000)⟩, ⟨124, true, (762871/1000000)⟩, ⟨137, true, (193601/1000000)⟩, ⟨167, true, (149297/1000000)⟩, ⟨367, true, (1767/15625)⟩, ⟨127, true, (126243/500000)⟩, ⟨17, true, (51361/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 88, [59, 7, 105], ⟨14, true, (499381/1000000)⟩⟩, ⟨.polynomial 61, [51, 115, 28], ⟨58, true, (30579/62500)⟩⟩, ⟨.polynomial 62, [12, 116, 28], ⟨78, true, (15233/40000)⟩⟩, ⟨.polynomial 63, [117, 25, 35], ⟨89, true, (47047/100000)⟩⟩, ⟨.polynomial 65, [32, 19, 111], ⟨123, true, (26119/62500)⟩⟩, ⟨.polynomial 66, [33, 35, 10], ⟨237, true, (7051/20000)⟩⟩, ⟨.polynomial 67, [34, 20, 59], ⟨239, true, (16871/40000)⟩⟩, ⟨.polynomial 68, [97, 13, 112], ⟨247, false, (531009/1000000)⟩⟩]
def state49 : List Endpoint := [⟨247, false, (531009/1000000)⟩, ⟨239, true, (16871/40000)⟩, ⟨237, true, (7051/20000)⟩, ⟨123, true, (26119/62500)⟩, ⟨89, true, (47047/100000)⟩, ⟨78, true, (15233/40000)⟩, ⟨58, true, (30579/62500)⟩, ⟨14, true, (499381/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨247, false, (531009/1000000)⟩, ⟨239, true, (16871/40000)⟩, ⟨237, true, (7051/20000)⟩, ⟨123, true, (26119/62500)⟩, ⟨89, true, (47047/100000)⟩, ⟨78, true, (15233/40000)⟩, ⟨58, true, (30579/62500)⟩, ⟨14, true, (499381/1000000)⟩, ⟨37, true, (85433/250000)⟩, ⟨249, true, (722363/1000000)⟩, ⟨124, true, (762871/1000000)⟩, ⟨137, true, (193601/1000000)⟩, ⟨167, true, (149297/1000000)⟩, ⟨367, true, (1767/15625)⟩, ⟨127, true, (126243/500000)⟩, ⟨17, true, (51361/250000)⟩, ⟨27, true, (138541/1000000)⟩, ⟨237, false, (117957/200000)⟩, ⟨457, true, (98627/1000000)⟩, ⟨678, false, (46753/125000)⟩, ⟨167, false, (58723/250000)⟩, ⟨269, true, (2748/15625)⟩, ⟨579, true, (133339/1000000)⟩, ⟨478, true, (5559/25000)⟩, ⟨378, true, (54807/500000)⟩, ⟨279, false, (89071/250000)⟩, ⟨127, false, (402409/1000000)⟩, ⟨368, true, (48527/500000)⟩, ⟨16, true, (96289/500000)⟩, ⟨678, true, (152181/1000000)⟩, ⟨568, true, (20751/100000)⟩, ⟨236, true, (66369/500000)⟩, ⟨467, true, (85783/500000)⟩, ⟨267, true, (26681/250000)⟩, ⟨247, true, (190543/500000)⟩, ⟨689, true, (42983/250000)⟩, ⟨567, true, (104461/1000000)⟩, ⟨134, false, (437139/500000)⟩, ⟨168, false, (386873/1000000)⟩, ⟨349, true, (1927/4000)⟩, ⟨245, true, (395093/1000000)⟩, ⟨157, true, (116733/1000000)⟩, ⟨234, true, (10671/62500)⟩, ⟨257, true, (147407/1000000)⟩, ⟨279, true, (193677/1000000)⟩, ⟨268, true, (50987/500000)⟩, ⟨178, true, (31389/200000)⟩, ⟨479, true, (64549/500000)⟩, ⟨347, true, (254097/1000000)⟩, ⟨149, true, (102169/1000000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 49, 55, 56, 57, 59, 64, 66, 68, 69, 70, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 69, [43, 14, 41], ⟨125, true, (258313/500000)⟩⟩, ⟨.polynomial 70, [83, 46, 31], ⟨258, true, (100621/250000)⟩⟩, ⟨.polynomial 71, [45, 46, 24], ⟨259, true, (474423/1000000)⟩⟩, ⟨.polynomial 72, [36, 48, 32], ⟨278, true, (360879/1000000)⟩⟩, ⟨.polynomial 73, [49, 25, 39], ⟨289, true, (224889/500000)⟩⟩, ⟨.polynomial 90, [53, 16, 81], ⟨134, true, (270349/500000)⟩⟩, ⟨.polynomial 91, [82, 38, 18], ⟨146, true, (413863/1000000)⟩⟩, ⟨.polynomial 74, [83, 30, 53], ⟨148, true, (94461/200000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (94461/200000)⟩, ⟨146, true, (413863/1000000)⟩, ⟨134, true, (270349/500000)⟩, ⟨289, true, (224889/500000)⟩, ⟨278, true, (360879/1000000)⟩, ⟨259, true, (474423/1000000)⟩, ⟨258, true, (100621/250000)⟩, ⟨125, true, (258313/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 75, [31, 55, 81], ⟨489, true, (222229/500000)⟩⟩, ⟨.polynomial 92, [50, 45, 21], ⟨156, true, (370491/1000000)⟩⟩, ⟨.polynomial 78, [20, 43, 93, 24, 10], ⟨126, true, (24693/125000)⟩⟩, ⟨.polynomial 6, [14, 92, 95, 5, 76], ⟨138, true, (135077/1000000)⟩⟩, ⟨.polynomial 7, [96, 51, 13, 93, 77], ⟨389, true, (31829/250000)⟩⟩, ⟨.polynomial 79, [55, 4, 22, 94, 66], ⟨248, true, (3489/20000)⟩⟩, ⟨.polynomial 94, [54, 63, 24, 91, 74], ⟨145, true, (63499/500000)⟩⟩, ⟨.polynomial 9, [107, 64, 101, 25, 85], ⟨129, true, (106839/1000000)⟩⟩]
def state51 : List Endpoint := [⟨129, true, (106839/1000000)⟩, ⟨145, true, (63499/500000)⟩, ⟨248, true, (3489/20000)⟩, ⟨389, true, (31829/250000)⟩, ⟨138, true, (135077/1000000)⟩, ⟨126, true, (24693/125000)⟩, ⟨156, true, (370491/1000000)⟩, ⟨489, true, (222229/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 95, [19, 90, 0, 27, 42], ⟨139, true, (147981/1000000)⟩⟩, ⟨.polynomial 106, [27, 92, 1, 2, 76], ⟨149, true, (6441/62500)⟩⟩, ⟨.polynomial 96, [20, 94, 52, 29, 44], ⟨347, true, (264819/1000000)⟩⟩, ⟨.polynomial 97, [53, 93, 63, 95, 45], ⟨479, true, (4151/31250)⟩⟩, ⟨.polynomial 11, [54, 93, 16, 0, 45], ⟨478, true, (234019/1000000)⟩⟩, ⟨.polynomial 80, [5, 94, 16, 95, 46], ⟨189, true, (36323/250000)⟩⟩, ⟨.polynomial 81, [62, 37, 7, 38, 32, 109, 81], ⟨47, true, (103471/500000)⟩⟩, ⟨.polynomial 82, [96, 33, 1, 57, 97, 9, 83], ⟨178, true, (2541/15625)⟩⟩]
def state52 : List Endpoint := [⟨178, true, (2541/15625)⟩, ⟨47, true, (103471/500000)⟩, ⟨189, true, (36323/250000)⟩, ⟨478, true, (234019/1000000)⟩, ⟨479, true, (4151/31250)⟩, ⟨347, true, (264819/1000000)⟩, ⟨149, true, (6441/62500)⟩, ⟨139, true, (147981/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 18, [102, 22, 51, 23, 12, 106, 88], ⟨168, true, (132981/1000000)⟩⟩, ⟨.polynomial 107, [17, 56, 13, 108, 106, 14, 62], ⟨268, true, (10709/100000)⟩⟩, ⟨.polynomial 22, [66, 104, 108, 20, 109, 106, 89], ⟨456, true, (106029/500000)⟩⟩, ⟨.polynomial 83, [37, 54, 19, 58, 13, 105, 83], ⟨346, true, (91933/500000)⟩⟩, ⟨.polynomial 24, [10, 59, 12, 0, 37, 106, 90], ⟨369, true, (22933/200000)⟩⟩, ⟨.polynomial 25, [119, 105, 116, 23, 37, 14, 99], ⟨357, true, (19543/100000)⟩⟩, ⟨.polynomial 26, [117, 22, 35, 15, 36, 106, 100], ⟨578, true, (18299/100000)⟩⟩, ⟨.polynomial 27, [27, 13, 104, 41, 26, 107, 83], ⟨279, true, (99581/500000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (99581/500000)⟩, ⟨578, true, (18299/100000)⟩, ⟨357, true, (19543/100000)⟩, ⟨369, true, (22933/200000)⟩, ⟨346, true, (91933/500000)⟩, ⟨456, true, (106029/500000)⟩, ⟨268, true, (10709/100000)⟩, ⟨168, true, (132981/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 99, [125, 22, 39, 114, 124, 5, 94], ⟨56, true, (193419/1000000)⟩⟩, ⟨.polynomial 28, [126, 74, 43, 120, 125, 51, 103], ⟨257, true, (74827/500000)⟩⟩, ⟨.polynomial 108, [115, 23, 20, 112, 118, 27, 72], ⟨234, true, (188911/1000000)⟩⟩, ⟨.polynomial 85, [75, 109, 112, 49, 32, 111, 95], ⟨157, true, (119049/1000000)⟩⟩, ⟨.polynomial 109, [30, 109, 24, 16, 117, 110, 88], ⟨379, true, (20419/200000)⟩⟩, ⟨.polynomial 35, [14, 52, 113], ⟨14, true, (252693/500000)⟩⟩, ⟨.polynomial 40, [66, 123, 13], ⟨18, true, (418559/1000000)⟩⟩, ⟨.polynomial 41, [70, 28, 117], ⟨123, true, (211641/500000)⟩⟩]
def state54 : List Endpoint := [⟨123, true, (211641/500000)⟩, ⟨18, true, (418559/1000000)⟩, ⟨14, true, (252693/500000)⟩, ⟨379, true, (20419/200000)⟩, ⟨157, true, (119049/1000000)⟩, ⟨234, true, (188911/1000000)⟩, ⟨257, true, (74827/500000)⟩, ⟨56, true, (193419/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨123, true, (211641/500000)⟩, ⟨18, true, (418559/1000000)⟩, ⟨14, true, (252693/500000)⟩, ⟨379, true, (20419/200000)⟩, ⟨157, true, (119049/1000000)⟩, ⟨234, true, (188911/1000000)⟩, ⟨257, true, (74827/500000)⟩, ⟨56, true, (193419/1000000)⟩, ⟨279, true, (99581/500000)⟩, ⟨578, true, (18299/100000)⟩, ⟨357, true, (19543/100000)⟩, ⟨369, true, (22933/200000)⟩, ⟨346, true, (91933/500000)⟩, ⟨456, true, (106029/500000)⟩, ⟨268, true, (10709/100000)⟩, ⟨168, true, (132981/1000000)⟩, ⟨178, true, (2541/15625)⟩, ⟨47, true, (103471/500000)⟩, ⟨189, true, (36323/250000)⟩, ⟨478, true, (234019/1000000)⟩, ⟨479, true, (4151/31250)⟩, ⟨347, true, (264819/1000000)⟩, ⟨149, true, (6441/62500)⟩, ⟨139, true, (147981/1000000)⟩, ⟨129, true, (106839/1000000)⟩, ⟨145, true, (63499/500000)⟩, ⟨389, true, (31829/250000)⟩, ⟨138, true, (135077/1000000)⟩, ⟨126, true, (24693/125000)⟩, ⟨146, true, (413863/1000000)⟩, ⟨247, false, (531009/1000000)⟩, ⟨89, true, (47047/100000)⟩, ⟨78, true, (15233/40000)⟩, ⟨249, true, (722363/1000000)⟩, ⟨124, true, (762871/1000000)⟩, ⟨137, true, (193601/1000000)⟩, ⟨167, true, (149297/1000000)⟩, ⟨367, true, (1767/15625)⟩, ⟨127, true, (126243/500000)⟩, ⟨17, true, (51361/250000)⟩, ⟨27, true, (138541/1000000)⟩, ⟨237, false, (117957/200000)⟩, ⟨457, true, (98627/1000000)⟩, ⟨678, false, (46753/125000)⟩, ⟨167, false, (58723/250000)⟩, ⟨579, true, (133339/1000000)⟩, ⟨378, true, (54807/500000)⟩, ⟨16, true, (96289/500000)⟩, ⟨678, true, (152181/1000000)⟩, ⟨568, true, (20751/100000)⟩, ⟨267, true, (26681/250000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (41840709619/63001000000)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 40, 44, 45, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 68, 69, 70, 73, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [84, 83, 13], ⟨245, true, (199029/500000)⟩⟩, ⟨.polynomial 101, [64, 85, 29], ⟨146, false, (585951/1000000)⟩⟩, ⟨.polynomial 43, [85, 16, 51], ⟨258, true, (1019/2500)⟩⟩, ⟨.polynomial 44, [9, 11, 48], ⟨259, true, (96431/200000)⟩⟩, ⟨.polynomial 45, [32, 18, 19], ⟨128, true, (87523/200000)⟩⟩, ⟨.polynomial 110, [55, 19, 53], ⟨278, true, (73199/200000)⟩⟩, ⟨.polynomial 102, [27, 9, 26], ⟨349, true, (249873/500000)⟩⟩, ⟨.polynomial 48, [84, 26, 23], ⟨148, true, (489643/1000000)⟩⟩]
def state55 : List Endpoint := [⟨148, true, (489643/1000000)⟩, ⟨349, true, (249873/500000)⟩, ⟨278, true, (73199/200000)⟩, ⟨128, true, (87523/200000)⟩, ⟨259, true, (96431/200000)⟩, ⟨258, true, (1019/2500)⟩, ⟨146, false, (585951/1000000)⟩, ⟨245, true, (199029/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 50, [27, 28, 82], ⟨489, true, (459851/1000000)⟩⟩, ⟨.polynomial 51, [13, 18, 25], ⟨158, true, (464663/1000000)⟩⟩, ⟨.polynomial 103, [2, 8], ⟨468, true, (104593/500000)⟩⟩, ⟨.polynomial 104, [55, 54], ⟨168, false, (92567/250000)⟩⟩, ⟨.polynomial 105, [37], ⟨134, false, (436501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [86, 25, 102, 103, 101, 23, 55], ⟨567, true, (6579/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [86, 93, 61, 104, 45, 40, 32], ⟨689, true, (178203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [84, 19, 54, 103, 109, 14, 49], ⟨247, true, (384243/1000000)⟩⟩]
def state56 : List Endpoint := [⟨247, true, (384243/1000000)⟩, ⟨689, true, (178203/1000000)⟩, ⟨567, true, (6579/62500)⟩, ⟨134, false, (436501/500000)⟩, ⟨168, false, (92567/250000)⟩, ⟨468, true, (104593/500000)⟩, ⟨158, true, (464663/1000000)⟩, ⟨489, true, (459851/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [85, 20, 55, 104, 108, 99, 44], ⟨267, true, (107731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [86, 21, 56, 105, 106, 30, 46], ⟨467, true, (87637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [85, 33, 104, 65, 113, 18, 103], ⟨236, true, (4181/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [83, 98, 47, 0, 16, 99, 9], ⟨568, true, (212673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [84, 99, 48, 1, 14, 66, 36], ⟨678, true, (156487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [85, 100, 49, 2, 29, 24, 96], ⟨679, true, (110681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [63, 59, 5, 3, 46, 45, 97], ⟨169, true, (3303/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [86, 52, 51, 107, 108, 105, 50], ⟨368, true, (12183/125000)⟩⟩]
def state57 : List Endpoint := [⟨368, true, (12183/125000)⟩, ⟨169, true, (3303/31250)⟩, ⟨679, true, (110681/1000000)⟩, ⟨678, true, (156487/1000000)⟩, ⟨568, true, (212673/1000000)⟩, ⟨236, true, (4181/31250)⟩, ⟨467, true, (87637/500000)⟩, ⟨267, true, (107731/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [87, 101, 62, 8, 87], ⟨127, false, (99813/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [88, 102, 63, 9, 86, 49], ⟨279, false, (70483/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [89, 103, 64, 10, 111, 108, 53], ⟨378, true, (22289/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [90, 104, 65, 11, 23, 105, 103], ⟨579, true, (134291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [58, 10, 11, 112, 121, 30, 67], ⟨16, true, (98179/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [59, 11, 12, 113, 63, 67], ⟨126, true, (198991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [60, 12, 13, 114, 63, 38], ⟨269, true, (181433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [61, 13, 14, 115, 6, 108], ⟨167, false, (11473/50000)⟩⟩]
def state58 : List Endpoint := [⟨167, false, (11473/50000)⟩, ⟨269, true, (181433/1000000)⟩, ⟨126, true, (198991/1000000)⟩, ⟨16, true, (98179/500000)⟩, ⟨579, true, (134291/1000000)⟩, ⟨378, true, (22289/200000)⟩, ⟨279, false, (70483/200000)⟩, ⟨127, false, (99813/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 7,8, false⟩, [62, 14, 15, 116, 88, 51], ⟨678, false, (182799/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [94, 53, 41, 17, 32, 111], ⟨457, true, (20219/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [93, 14, 48, 117, 74, 122, 66], ⟨67, true, (27473/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, true⟩, [22, 112, 70, 56, 101, 99], ⟨237, false, (294841/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [34, 72, 18, 113, 130, 129, 128], ⟨27, true, (140391/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [89, 111, 57, 56, 39, 38, 124], ⟨17, true, (52753/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [90, 112, 58, 57, 72, 33, 62], ⟨127, true, (4041/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [91, 113, 59, 58, 51, 15, 50], ⟨367, true, (114907/1000000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (114907/1000000)⟩, ⟨127, true, (4041/15625)⟩, ⟨17, true, (52753/250000)⟩, ⟨27, true, (140391/1000000)⟩, ⟨237, false, (294841/500000)⟩, ⟨67, true, (27473/200000)⟩, ⟨457, true, (20219/200000)⟩, ⟨678, false, (182799/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨367, true, (114907/1000000)⟩, ⟨127, true, (4041/15625)⟩, ⟨17, true, (52753/250000)⟩, ⟨27, true, (140391/1000000)⟩, ⟨237, false, (294841/500000)⟩, ⟨67, true, (27473/200000)⟩, ⟨457, true, (20219/200000)⟩, ⟨678, false, (182799/500000)⟩, ⟨167, false, (11473/50000)⟩, ⟨269, true, (181433/1000000)⟩, ⟨126, true, (198991/1000000)⟩, ⟨16, true, (98179/500000)⟩, ⟨579, true, (134291/1000000)⟩, ⟨378, true, (22289/200000)⟩, ⟨279, false, (70483/200000)⟩, ⟨127, false, (99813/250000)⟩, ⟨368, true, (12183/125000)⟩, ⟨169, true, (3303/31250)⟩, ⟨679, true, (110681/1000000)⟩, ⟨678, true, (156487/1000000)⟩, ⟨568, true, (212673/1000000)⟩, ⟨236, true, (4181/31250)⟩, ⟨467, true, (87637/500000)⟩, ⟨267, true, (107731/1000000)⟩, ⟨247, true, (384243/1000000)⟩, ⟨689, true, (178203/1000000)⟩, ⟨567, true, (6579/62500)⟩, ⟨168, false, (92567/250000)⟩, ⟨468, true, (104593/500000)⟩, ⟨489, true, (459851/1000000)⟩, ⟨148, true, (489643/1000000)⟩, ⟨349, true, (249873/500000)⟩, ⟨245, true, (199029/500000)⟩, ⟨157, true, (119049/1000000)⟩, ⟨234, true, (188911/1000000)⟩, ⟨257, true, (74827/500000)⟩, ⟨56, true, (193419/1000000)⟩, ⟨279, true, (99581/500000)⟩, ⟨578, true, (18299/100000)⟩, ⟨369, true, (22933/200000)⟩, ⟨268, true, (10709/100000)⟩, ⟨168, true, (132981/1000000)⟩, ⟨47, true, (103471/500000)⟩, ⟨478, true, (234019/1000000)⟩, ⟨479, true, (4151/31250)⟩, ⟨347, true, (264819/1000000)⟩, ⟨149, true, (6441/62500)⟩, ⟨139, true, (147981/1000000)⟩, ⟨138, true, (135077/1000000)⟩, ⟨146, true, (413863/1000000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (6458292413/7875125000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 39, 44, 45, 46, 47, 48, 49, 51, 54, 55, 57, 59, 60, 61, 62, 63, 67, 69, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [51, 71, 44, 43, 49, 41, 17], ⟨167, true, (152387/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 72, 13, 39, 79, 49, 48], ⟨137, true, (24683/125000)⟩⟩, ⟨.polynomial 54, [25, 1], ⟨124, true, (95871/125000)⟩⟩, ⟨.polynomial 55, [26, 21], ⟨249, true, (362631/500000)⟩⟩, ⟨.polynomial 57, [91, 9, 4], ⟨37, true, (43159/125000)⟩⟩, ⟨.polynomial 88, [47, 7, 79], ⟨14, true, (255477/500000)⟩⟩, ⟨.polynomial 61, [42, 89, 26], ⟨58, true, (124773/250000)⟩⟩, ⟨.polynomial 62, [12, 90, 26], ⟨78, true, (96713/250000)⟩⟩]
def state60 : List Endpoint := [⟨78, true, (96713/250000)⟩, ⟨58, true, (124773/250000)⟩, ⟨14, true, (255477/500000)⟩, ⟨37, true, (43159/125000)⟩, ⟨249, true, (362631/500000)⟩, ⟨124, true, (95871/125000)⟩, ⟨137, true, (24683/125000)⟩, ⟨167, true, (152387/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 65, [29, 18, 84], ⟨123, true, (425783/1000000)⟩⟩, ⟨.polynomial 66, [30, 32, 9], ⟨237, true, (35643/100000)⟩⟩, ⟨.polynomial 67, [31, 19, 49], ⟨239, true, (42989/100000)⟩⟩, ⟨.polynomial 68, [72, 12, 85], ⟨247, false, (524871/1000000)⟩⟩, ⟨.polynomial 111, [0, 93, 35], ⟨467, false, (16207/50000)⟩⟩, ⟨.polynomial 69, [48, 14, 46], ⟨125, true, (527327/1000000)⟩⟩, ⟨.polynomial 70, [94, 54, 34], ⟨258, true, (412763/1000000)⟩⟩, ⟨.polynomial 71, [50, 52, 27], ⟨259, true, (483107/1000000)⟩⟩]
def state61 : List Endpoint := [⟨259, true, (483107/1000000)⟩, ⟨258, true, (412763/1000000)⟩, ⟨125, true, (527327/1000000)⟩, ⟨467, false, (16207/50000)⟩, ⟨247, false, (524871/1000000)⟩, ⟨239, true, (42989/100000)⟩, ⟨237, true, (35643/100000)⟩, ⟨123, true, (425783/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 72, [39, 56, 35], ⟨278, true, (92827/250000)⟩⟩, ⟨.polynomial 73, [57, 26, 42], ⟨289, true, (233363/500000)⟩⟩, ⟨.polynomial 90, [63, 16, 92], ⟨134, true, (555283/1000000)⟩⟩, ⟨.polynomial 91, [93, 41, 18], ⟨146, true, (420661/1000000)⟩⟩, ⟨.polynomial 92, [53, 46, 19], ⟨156, true, (3767/10000)⟩⟩, ⟨.polynomial 78, [18, 44, 102, 22, 9], ⟨126, true, (101623/500000)⟩⟩, ⟨.polynomial 93, [103, 59, 18, 45, 10], ⟨269, true, (3683/20000)⟩⟩, ⟨.polynomial 6, [14, 102, 105, 4, 87], ⟨138, true, (138243/1000000)⟩⟩]
def state62 : List Endpoint := [⟨138, true, (138243/1000000)⟩, ⟨269, true, (3683/20000)⟩, ⟨126, true, (101623/500000)⟩, ⟨156, true, (3767/10000)⟩, ⟨146, true, (420661/1000000)⟩, ⟨134, true, (555283/1000000)⟩, ⟨289, true, (233363/500000)⟩, ⟨278, true, (92827/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 7, [106, 55, 13, 103, 88], ⟨389, true, (32749/250000)⟩⟩, ⟨.polynomial 79, [59, 54, 21, 104, 78], ⟨248, true, (7527/40000)⟩⟩, ⟨.polynomial 94, [58, 72, 23, 101, 85], ⟨145, true, (128181/1000000)⟩⟩, ⟨.polynomial 9, [117, 73, 111, 24, 96], ⟨129, true, (53727/500000)⟩⟩, ⟨.polynomial 95, [19, 100, 0, 26, 43], ⟨139, true, (6093/40000)⟩⟩, ⟨.polynomial 106, [26, 102, 1, 2, 87], ⟨149, true, (103771/1000000)⟩⟩, ⟨.polynomial 112, [111, 49, 53, 58, 17], ⟨268, true, (114423/1000000)⟩⟩, ⟨.polynomial 96, [21, 105, 55, 29, 46], ⟨347, true, (136533/500000)⟩⟩]
def state63 : List Endpoint := [⟨347, true, (136533/500000)⟩, ⟨268, true, (114423/1000000)⟩, ⟨149, true, (103771/1000000)⟩, ⟨139, true, (6093/40000)⟩, ⟨129, true, (53727/500000)⟩, ⟨145, true, (128181/1000000)⟩, ⟨248, true, (7527/40000)⟩, ⟨389, true, (32749/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 97, [56, 104, 69, 106, 47], ⟨479, true, (27179/200000)⟩⟩, ⟨.polynomial 11, [57, 104, 16, 0, 47], ⟨478, true, (244579/1000000)⟩⟩, ⟨.polynomial 80, [6, 105, 16, 106, 48], ⟨189, true, (75761/500000)⟩⟩, ⟨.polynomial 81, [67, 37, 8, 38, 32, 120, 93], ⟨47, true, (211341/1000000)⟩⟩, ⟨.polynomial 82, [107, 33, 1, 60, 108, 10, 95], ⟨178, true, (16777/100000)⟩⟩, ⟨.polynomial 18, [113, 22, 53, 23, 13, 117, 100], ⟨168, true, (34077/250000)⟩⟩, ⟨.polynomial 22, [70, 114, 118, 19, 119, 116, 100], ⟨456, true, (214531/1000000)⟩⟩, ⟨.polynomial 83, [36, 55, 69, 60, 13, 115, 94], ⟨346, true, (189643/1000000)⟩⟩]
def state64 : List Endpoint := [⟨346, true, (189643/1000000)⟩, ⟨456, true, (214531/1000000)⟩, ⟨168, true, (34077/250000)⟩, ⟨178, true, (16777/100000)⟩, ⟨47, true, (211341/1000000)⟩, ⟨189, true, (75761/500000)⟩, ⟨478, true, (244579/1000000)⟩, ⟨479, true, (27179/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨346, true, (189643/1000000)⟩, ⟨456, true, (214531/1000000)⟩, ⟨168, true, (34077/250000)⟩, ⟨178, true, (16777/100000)⟩, ⟨47, true, (211341/1000000)⟩, ⟨189, true, (75761/500000)⟩, ⟨478, true, (244579/1000000)⟩, ⟨479, true, (27179/200000)⟩, ⟨347, true, (136533/500000)⟩, ⟨268, true, (114423/1000000)⟩, ⟨149, true, (103771/1000000)⟩, ⟨139, true, (6093/40000)⟩, ⟨129, true, (53727/500000)⟩, ⟨145, true, (128181/1000000)⟩, ⟨248, true, (7527/40000)⟩, ⟨389, true, (32749/250000)⟩, ⟨138, true, (138243/1000000)⟩, ⟨269, true, (3683/20000)⟩, ⟨126, true, (101623/500000)⟩, ⟨156, true, (3767/10000)⟩, ⟨146, true, (420661/1000000)⟩, ⟨134, true, (555283/1000000)⟩, ⟨289, true, (233363/500000)⟩, ⟨278, true, (92827/250000)⟩, ⟨259, true, (483107/1000000)⟩, ⟨247, false, (524871/1000000)⟩, ⟨78, true, (96713/250000)⟩, ⟨58, true, (124773/250000)⟩, ⟨14, true, (255477/500000)⟩, ⟨37, true, (43159/125000)⟩, ⟨249, true, (362631/500000)⟩, ⟨124, true, (95871/125000)⟩, ⟨167, true, (152387/1000000)⟩, ⟨367, true, (114907/1000000)⟩, ⟨127, true, (4041/15625)⟩, ⟨17, true, (52753/250000)⟩, ⟨27, true, (140391/1000000)⟩, ⟨237, false, (294841/500000)⟩, ⟨457, true, (20219/200000)⟩, ⟨678, false, (182799/500000)⟩, ⟨167, false, (11473/50000)⟩, ⟨16, true, (98179/500000)⟩, ⟨579, true, (134291/1000000)⟩, ⟨378, true, (22289/200000)⟩, ⟨678, true, (156487/1000000)⟩, ⟨568, true, (212673/1000000)⟩, ⟨236, true, (4181/31250)⟩, ⟨267, true, (107731/1000000)⟩, ⟨247, true, (384243/1000000)⟩, ⟨689, true, (178203/1000000)⟩, ⟨168, false, (92567/250000)⟩, ⟨148, true, (489643/1000000)⟩, ⟨245, true, (199029/500000)⟩, ⟨157, true, (119049/1000000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (51622726799/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574972079681/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 48, 51, 52, 53, 59, 60, 61, 63, 64, 65, 67, 70, 72, 73, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 24, [10, 46, 12, 0, 30, 79, 64], ⟨369, true, (58021/500000)⟩⟩, ⟨.polynomial 25, [92, 78, 89, 22, 30, 14, 73], ⟨357, true, (198371/1000000)⟩⟩, ⟨.polynomial 26, [90, 53, 28, 15, 29, 79, 74], ⟨578, true, (18797/100000)⟩⟩, ⟨.polynomial 27, [26, 13, 77, 34, 25, 80, 59], ⟨279, true, (203541/1000000)⟩⟩, ⟨.polynomial 99, [98, 23, 32, 87, 97, 5, 68], ⟨56, true, (98443/500000)⟩⟩, ⟨.polynomial 28, [99, 58, 36, 93, 98, 43, 77], ⟨257, true, (151323/1000000)⟩⟩, ⟨.polynomial 108, [88, 24, 20, 85, 91, 26, 56], ⟨234, true, (20397/100000)⟩⟩, ⟨.polynomial 85, [59, 82, 85, 41, 31, 84, 69], ⟨157, true, (15117/125000)⟩⟩]
def state65 : List Endpoint := [⟨157, true, (15117/125000)⟩, ⟨234, true, (20397/100000)⟩, ⟨257, true, (151323/1000000)⟩, ⟨56, true, (98443/500000)⟩, ⟨279, true, (203541/1000000)⟩, ⟨578, true, (18797/100000)⟩, ⟨357, true, (198371/1000000)⟩, ⟨369, true, (58021/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 109, [29, 82, 24, 15, 90, 83, 64], ⟨379, true, (105017/1000000)⟩⟩, ⟨.polynomial 35, [13, 44, 86], ⟨14, true, (515353/1000000)⟩⟩, ⟨.polynomial 40, [51, 96, 12], ⟨18, true, (212833/500000)⟩⟩, ⟨.polynomial 41, [57, 29, 90], ⟨123, true, (215019/500000)⟩⟩, ⟨.polynomial 42, [96, 95, 13], ⟨245, true, (400531/1000000)⟩⟩, ⟨.polynomial 101, [77, 97, 31], ⟨146, false, (580249/1000000)⟩⟩, ⟨.polynomial 113, [62, 76, 10], ⟨479, false, (288711/1000000)⟩⟩, ⟨.polynomial 43, [98, 24, 60], ⟨258, true, (6564/15625)⟩⟩]
def state66 : List Endpoint := [⟨258, true, (6564/15625)⟩, ⟨479, false, (288711/1000000)⟩, ⟨146, false, (580249/1000000)⟩, ⟨245, true, (400531/1000000)⟩, ⟨123, true, (215019/500000)⟩, ⟨18, true, (212833/500000)⟩, ⟨14, true, (515353/1000000)⟩, ⟨379, true, (105017/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 44, [10, 12, 58], ⟨259, true, (97831/200000)⟩⟩, ⟨.polynomial 45, [35, 26, 19], ⟨128, true, (453977/1000000)⟩⟩, ⟨.polynomial 110, [65, 27, 62], ⟨278, true, (378641/1000000)⟩⟩, ⟨.polynomial 46, [28, 36, 68], ⟨289, true, (59597/125000)⟩⟩, ⟨.polynomial 48, [97, 26, 23], ⟨148, true, (505349/1000000)⟩⟩, ⟨.polynomial 50, [28, 76, 95], ⟨478, false, (462531/1000000)⟩⟩, ⟨.polynomial 50, [28, 29, 96], ⟨489, true, (236737/500000)⟩⟩, ⟨.polynomial 51, [15, 20, 26], ⟨158, true, (119169/250000)⟩⟩]
def state67 : List Endpoint := [⟨158, true, (119169/250000)⟩, ⟨489, true, (236737/500000)⟩, ⟨478, false, (462531/1000000)⟩, ⟨148, true, (505349/1000000)⟩, ⟨289, true, (59597/125000)⟩, ⟨278, true, (378641/1000000)⟩, ⟨128, true, (453977/1000000)⟩, ⟨259, true, (97831/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 103, [3, 10], ⟨468, true, (218713/1000000)⟩⟩, ⟨.polynomial 104, [65, 64], ⟨168, false, (357069/1000000)⟩⟩, ⟨.polynomial 105, [39], ⟨134, false, (871819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [100, 27, 116, 117, 115, 25, 65], ⟨567, true, (52939/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [98, 20, 63, 116, 122, 15, 59], ⟨247, true, (48327/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [99, 21, 64, 117, 121, 112, 47], ⟨267, true, (54267/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [100, 22, 65, 118, 119, 31, 50], ⟨467, true, (178027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [99, 33, 117, 72, 126, 19, 116], ⟨236, true, (67313/500000)⟩⟩]
def state68 : List Endpoint := [⟨236, true, (67313/500000)⟩, ⟨467, true, (178027/1000000)⟩, ⟨267, true, (54267/500000)⟩, ⟨247, true, (48327/125000)⟩, ⟨567, true, (52939/500000)⟩, ⟨134, false, (871819/1000000)⟩, ⟨168, false, (357069/1000000)⟩, ⟨468, true, (218713/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨236, true, (67313/500000)⟩, ⟨467, true, (178027/1000000)⟩, ⟨267, true, (54267/500000)⟩, ⟨247, true, (48327/125000)⟩, ⟨567, true, (52939/500000)⟩, ⟨134, false, (871819/1000000)⟩, ⟨168, false, (357069/1000000)⟩, ⟨468, true, (218713/1000000)⟩, ⟨158, true, (119169/250000)⟩, ⟨489, true, (236737/500000)⟩, ⟨478, false, (462531/1000000)⟩, ⟨148, true, (505349/1000000)⟩, ⟨289, true, (59597/125000)⟩, ⟨278, true, (378641/1000000)⟩, ⟨128, true, (453977/1000000)⟩, ⟨259, true, (97831/200000)⟩, ⟨258, true, (6564/15625)⟩, ⟨479, false, (288711/1000000)⟩, ⟨146, false, (580249/1000000)⟩, ⟨245, true, (400531/1000000)⟩, ⟨18, true, (212833/500000)⟩, ⟨14, true, (515353/1000000)⟩, ⟨379, true, (105017/1000000)⟩, ⟨157, true, (15117/125000)⟩, ⟨234, true, (20397/100000)⟩, ⟨257, true, (151323/1000000)⟩, ⟨56, true, (98443/500000)⟩, ⟨279, true, (203541/1000000)⟩, ⟨578, true, (18797/100000)⟩, ⟨369, true, (58021/500000)⟩, ⟨346, true, (189643/1000000)⟩, ⟨168, true, (34077/250000)⟩, ⟨178, true, (16777/100000)⟩, ⟨47, true, (211341/1000000)⟩, ⟨189, true, (75761/500000)⟩, ⟨478, true, (244579/1000000)⟩, ⟨479, true, (27179/200000)⟩, ⟨347, true, (136533/500000)⟩, ⟨268, true, (114423/1000000)⟩, ⟨149, true, (103771/1000000)⟩, ⟨139, true, (6093/40000)⟩, ⟨129, true, (53727/500000)⟩, ⟨389, true, (32749/250000)⟩, ⟨138, true, (138243/1000000)⟩, ⟨126, true, (101623/500000)⟩, ⟨146, true, (420661/1000000)⟩, ⟨247, false, (524871/1000000)⟩, ⟨78, true, (96713/250000)⟩, ⟨249, true, (362631/500000)⟩, ⟨124, true, (95871/125000)⟩, ⟨167, true, (152387/1000000)⟩, ⟨367, true, (114907/1000000)⟩, ⟨127, true, (4041/15625)⟩, ⟨17, true, (52753/250000)⟩, ⟨27, true, (140391/1000000)⟩, ⟨237, false, (294841/500000)⟩, ⟨378, true, (22289/200000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 50, 52, 57, 58, 62, 63, 64, 65, 66, 67, 68, 69, 75, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 124, 125, 126, 127] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 81, 44, 0, 16, 82, 8], ⟨568, true, (108677/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 82, 45, 1, 14, 57, 33], ⟨678, true, (32117/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 83, 46, 2, 29, 24, 79], ⟨679, true, (112277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 84, 47, 3, 15, 45, 37], ⟨689, true, (183907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [59, 55, 6, 4, 45, 44, 81], ⟨169, true, (21347/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 50, 49, 91, 92, 89, 48], ⟨368, true, (489/5000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [73, 85, 58, 9, 73], ⟨127, false, (396879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [74, 86, 59, 10, 72, 48], ⟨279, false, (349481/1000000)⟩⟩]
def state69 : List Endpoint := [⟨279, false, (349481/1000000)⟩, ⟨127, false, (396879/1000000)⟩, ⟨368, true, (489/5000)⟩, ⟨169, true, (21347/200000)⟩, ⟨689, true, (183907/1000000)⟩, ⟨679, true, (112277/1000000)⟩, ⟨678, true, (32117/200000)⟩, ⟨568, true, (108677/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [75, 87, 60, 11, 95, 92, 51], ⟨378, true, (28239/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [76, 88, 61, 12, 24, 89, 87], ⟨579, true, (135033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [56, 11, 12, 96, 103, 31, 63], ⟨16, true, (40249/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [57, 12, 13, 97, 60, 63], ⟨126, true, (10221/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [58, 13, 14, 98, 60, 39], ⟨269, true, (37207/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,8, false⟩, [59, 14, 15, 99, 79, 23], ⟨468, false, (488529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [60, 15, 16, 100, 79, 31], ⟨469, false, (9236/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [61, 16, 17, 101, 8, 94], ⟨167, false, (11263/50000)⟩⟩]
def state70 : List Endpoint := [⟨167, false, (11263/50000)⟩, ⟨469, false, (9236/15625)⟩, ⟨468, false, (488529/1000000)⟩, ⟨269, true, (37207/200000)⟩, ⟨126, true, (10221/50000)⟩, ⟨16, true, (40249/200000)⟩, ⟨579, true, (135033/1000000)⟩, ⟨378, true, (28239/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [62, 17, 18, 102, 76, 25, 92], ⟨689, false, (106391/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [82, 53, 44, 20, 36, 97], ⟨457, true, (103121/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [81, 17, 56, 103, 72, 108, 65], ⟨67, true, (34699/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [37, 69, 20, 98, 113, 112, 111], ⟨27, true, (141847/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 6,8, true⟩, [5, 17, 56, 21, 6, 3], ⟨678, false, (357253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [79, 97, 57, 56, 42, 41, 110], ⟨17, true, (215191/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [80, 98, 58, 57, 71, 36, 63], ⟨127, true, (66067/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [81, 99, 59, 58, 53, 17, 52], ⟨367, true, (58303/500000)⟩⟩]
def state71 : List Endpoint := [⟨367, true, (58303/500000)⟩, ⟨127, true, (66067/250000)⟩, ⟨17, true, (215191/1000000)⟩, ⟨678, false, (357253/1000000)⟩, ⟨27, true, (141847/1000000)⟩, ⟨67, true, (34699/250000)⟩, ⟨457, true, (103121/1000000)⟩, ⟨689, false, (106391/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨367, true, (58303/500000)⟩, ⟨127, true, (66067/250000)⟩, ⟨17, true, (215191/1000000)⟩, ⟨678, false, (357253/1000000)⟩, ⟨27, true, (141847/1000000)⟩, ⟨67, true, (34699/250000)⟩, ⟨457, true, (103121/1000000)⟩, ⟨167, false, (11263/50000)⟩, ⟨269, true, (37207/200000)⟩, ⟨126, true, (10221/50000)⟩, ⟨16, true, (40249/200000)⟩, ⟨579, true, (135033/1000000)⟩, ⟨378, true, (28239/250000)⟩, ⟨279, false, (349481/1000000)⟩, ⟨127, false, (396879/1000000)⟩, ⟨368, true, (489/5000)⟩, ⟨169, true, (21347/200000)⟩, ⟨689, true, (183907/1000000)⟩, ⟨679, true, (112277/1000000)⟩, ⟨678, true, (32117/200000)⟩, ⟨568, true, (108677/500000)⟩, ⟨236, true, (67313/500000)⟩, ⟨467, true, (178027/1000000)⟩, ⟨267, true, (54267/500000)⟩, ⟨247, true, (48327/125000)⟩, ⟨567, true, (52939/500000)⟩, ⟨134, false, (871819/1000000)⟩, ⟨168, false, (357069/1000000)⟩, ⟨468, true, (218713/1000000)⟩, ⟨489, true, (236737/500000)⟩, ⟨148, true, (505349/1000000)⟩, ⟨245, true, (400531/1000000)⟩, ⟨157, true, (15117/125000)⟩, ⟨234, true, (20397/100000)⟩, ⟨257, true, (151323/1000000)⟩, ⟨56, true, (98443/500000)⟩, ⟨279, true, (203541/1000000)⟩, ⟨578, true, (18797/100000)⟩, ⟨168, true, (34077/250000)⟩, ⟨47, true, (211341/1000000)⟩, ⟨478, true, (244579/1000000)⟩, ⟨479, true, (27179/200000)⟩, ⟨347, true, (136533/500000)⟩, ⟨268, true, (114423/1000000)⟩, ⟨149, true, (103771/1000000)⟩, ⟨139, true, (6093/40000)⟩, ⟨138, true, (138243/1000000)⟩, ⟨146, true, (420661/1000000)⟩, ⟨589, false, (10786796693/15750250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 43, 47, 48, 49, 50, 51, 52, 55, 57, 59, 60, 61, 62, 63, 64, 67, 69, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [49, 67, 41, 40, 47, 38, 16], ⟨167, true, (154771/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 68, 12, 38, 75, 47, 46], ⟨137, true, (200617/1000000)⟩⟩, ⟨.polynomial 54, [25, 1], ⟨124, true, (154031/200000)⟩⟩, ⟨.polynomial 55, [26, 21], ⟨249, true, (727661/1000000)⟩⟩, ⟨.polynomial 88, [43, 6, 74], ⟨14, true, (129883/250000)⟩⟩, ⟨.polynomial 61, [40, 84, 25], ⟨58, true, (12681/25000)⟩⟩, ⟨.polynomial 62, [11, 85, 25], ⟨78, true, (392381/1000000)⟩⟩, ⟨.polynomial 65, [28, 16, 79], ⟨123, true, (216023/500000)⟩⟩]
def state72 : List Endpoint := [⟨123, true, (216023/500000)⟩, ⟨78, true, (392381/1000000)⟩, ⟨58, true, (12681/25000)⟩, ⟨14, true, (129883/250000)⟩, ⟨249, true, (727661/1000000)⟩, ⟨124, true, (154031/200000)⟩, ⟨137, true, (200617/1000000)⟩, ⟨167, true, (154771/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 66, [29, 31, 8], ⟨237, true, (179883/500000)⟩⟩, ⟨.polynomial 68, [67, 10, 79], ⟨247, false, (519227/1000000)⟩⟩, ⟨.polynomial 111, [0, 87, 33], ⟨467, false, (317693/1000000)⟩⟩, ⟨.polynomial 69, [45, 12, 43], ⟨125, true, (536527/1000000)⟩⟩, ⟨.polynomial 70, [88, 55, 32], ⟨258, true, (424777/1000000)⟩⟩, ⟨.polynomial 71, [47, 49, 24], ⟨259, true, (489897/1000000)⟩⟩, ⟨.polynomial 72, [37, 57, 33], ⟨278, true, (191771/500000)⟩⟩, ⟨.polynomial 73, [58, 23, 32], ⟨289, true, (96873/200000)⟩⟩]
def state73 : List Endpoint := [⟨289, true, (96873/200000)⟩, ⟨278, true, (191771/500000)⟩, ⟨259, true, (489897/1000000)⟩, ⟨258, true, (424777/1000000)⟩, ⟨125, true, (536527/1000000)⟩, ⟨467, false, (317693/1000000)⟩, ⟨247, false, (519227/1000000)⟩, ⟨237, true, (179883/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 90, [58, 14, 86], ⟨134, true, (566683/1000000)⟩⟩, ⟨.polynomial 91, [87, 39, 16], ⟨146, true, (212899/500000)⟩⟩, ⟨.polynomial 92, [50, 43, 17], ⟨156, true, (76317/200000)⟩⟩, ⟨.polynomial 78, [16, 42, 96, 20, 9], ⟨126, true, (208319/1000000)⟩⟩, ⟨.polynomial 93, [97, 56, 16, 43, 10], ⟨269, true, (188559/1000000)⟩⟩, ⟨.polynomial 6, [13, 96, 99, 4, 82], ⟨138, true, (35183/250000)⟩⟩, ⟨.polynomial 114, [55, 52, 19, 97, 48], ⟨248, true, (100193/500000)⟩⟩, ⟨.polynomial 94, [54, 67, 20, 94, 79], ⟨145, true, (129137/1000000)⟩⟩]
def state74 : List Endpoint := [⟨145, true, (129137/1000000)⟩, ⟨248, true, (100193/500000)⟩, ⟨138, true, (35183/250000)⟩, ⟨269, true, (188559/1000000)⟩, ⟨126, true, (208319/1000000)⟩, ⟨156, true, (76317/200000)⟩, ⟨146, true, (212899/500000)⟩, ⟨134, true, (566683/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 9, [108, 68, 104, 21, 90], ⟨129, true, (3373/31250)⟩⟩, ⟨.polynomial 95, [17, 93, 0, 23, 39], ⟨139, true, (779/5000)⟩⟩, ⟨.polynomial 106, [23, 95, 1, 2, 81], ⟨149, true, (104333/1000000)⟩⟩, ⟨.polynomial 112, [104, 46, 50, 55, 16], ⟨268, true, (1902/15625)⟩⟩, ⟨.polynomial 96, [19, 98, 52, 26, 42], ⟨347, true, (69933/250000)⟩⟩, ⟨.polynomial 97, [53, 97, 65, 99, 43], ⟨479, true, (13829/100000)⟩⟩, ⟨.polynomial 11, [54, 97, 15, 0, 43], ⟨478, true, (254649/1000000)⟩⟩, ⟨.polynomial 115, [109, 60, 15, 106, 88], ⟨389, true, (13497/100000)⟩⟩]
def state75 : List Endpoint := [⟨389, true, (13497/100000)⟩, ⟨478, true, (254649/1000000)⟩, ⟨479, true, (13829/100000)⟩, ⟨347, true, (69933/250000)⟩, ⟨268, true, (1902/15625)⟩, ⟨149, true, (104333/1000000)⟩, ⟨139, true, (779/5000)⟩, ⟨129, true, (3373/31250)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 80, [7, 99, 16, 100, 45], ⟨189, true, (9851/62500)⟩⟩, ⟨.polynomial 81, [64, 35, 9, 37, 30, 114, 88], ⟨47, true, (214773/1000000)⟩⟩, ⟨.polynomial 116, [106, 30, 50, 67, 8, 111, 92], ⟨369, true, (118577/1000000)⟩⟩, ⟨.polynomial 82, [102, 32, 2, 59, 103, 12, 91], ⟨178, true, (86251/500000)⟩⟩, ⟨.polynomial 18, [108, 23, 51, 24, 14, 112, 96], ⟨168, true, (13953/100000)⟩⟩, ⟨.polynomial 22, [68, 109, 113, 20, 114, 111, 96], ⟨456, true, (108243/500000)⟩⟩, ⟨.polynomial 83, [35, 53, 68, 59, 15, 110, 90], ⟨346, true, (7789/40000)⟩⟩, ⟨.polynomial 26, [120, 69, 32, 15, 33, 109, 105], ⟨578, true, (38471/200000)⟩⟩]
def state76 : List Endpoint := [⟨578, true, (38471/200000)⟩, ⟨346, true, (7789/40000)⟩, ⟨456, true, (108243/500000)⟩, ⟨168, true, (13953/100000)⟩, ⟨178, true, (86251/500000)⟩, ⟨369, true, (118577/1000000)⟩, ⟨47, true, (214773/1000000)⟩, ⟨189, true, (9851/62500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨578, true, (38471/200000)⟩, ⟨346, true, (7789/40000)⟩, ⟨456, true, (108243/500000)⟩, ⟨168, true, (13953/100000)⟩, ⟨178, true, (86251/500000)⟩, ⟨369, true, (118577/1000000)⟩, ⟨47, true, (214773/1000000)⟩, ⟨189, true, (9851/62500)⟩, ⟨389, true, (13497/100000)⟩, ⟨478, true, (254649/1000000)⟩, ⟨479, true, (13829/100000)⟩, ⟨347, true, (69933/250000)⟩, ⟨268, true, (1902/15625)⟩, ⟨149, true, (104333/1000000)⟩, ⟨139, true, (779/5000)⟩, ⟨129, true, (3373/31250)⟩, ⟨145, true, (129137/1000000)⟩, ⟨248, true, (100193/500000)⟩, ⟨138, true, (35183/250000)⟩, ⟨269, true, (188559/1000000)⟩, ⟨126, true, (208319/1000000)⟩, ⟨156, true, (76317/200000)⟩, ⟨146, true, (212899/500000)⟩, ⟨134, true, (566683/1000000)⟩, ⟨289, true, (96873/200000)⟩, ⟨278, true, (191771/500000)⟩, ⟨259, true, (489897/1000000)⟩, ⟨247, false, (519227/1000000)⟩, ⟨78, true, (392381/1000000)⟩, ⟨14, true, (129883/250000)⟩, ⟨124, true, (154031/200000)⟩, ⟨137, true, (200617/1000000)⟩, ⟨167, true, (154771/1000000)⟩, ⟨127, true, (66067/250000)⟩, ⟨17, true, (215191/1000000)⟩, ⟨678, false, (357253/1000000)⟩, ⟨27, true, (141847/1000000)⟩, ⟨457, true, (103121/1000000)⟩, ⟨167, false, (11263/50000)⟩, ⟨16, true, (40249/200000)⟩, ⟨579, true, (135033/1000000)⟩, ⟨378, true, (28239/250000)⟩, ⟨689, true, (183907/1000000)⟩, ⟨678, true, (32117/200000)⟩, ⟨236, true, (67313/500000)⟩, ⟨267, true, (54267/500000)⟩, ⟨247, true, (48327/125000)⟩, ⟨168, false, (357069/1000000)⟩, ⟨468, true, (218713/1000000)⟩, ⟨245, true, (400531/1000000)⟩, ⟨157, true, (15117/125000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 33, 35, 37, 38, 39, 41, 42, 43, 44, 46, 47, 50, 51, 52, 57, 59, 61, 63, 64, 67, 68, 71, 72, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 27, [25, 13, 69, 30, 24, 72, 52], ⟨279, true, (104043/500000)⟩⟩, ⟨.polynomial 99, [88, 22, 30, 79, 87, 3, 61], ⟨56, true, (99779/500000)⟩⟩, ⟨.polynomial 28, [89, 52, 32, 85, 88, 39, 70], ⟨257, true, (76333/500000)⟩⟩, ⟨.polynomial 108, [80, 23, 20, 77, 83, 25, 50], ⟨234, true, (217349/1000000)⟩⟩, ⟨.polynomial 85, [53, 74, 77, 37, 30, 76, 62], ⟨157, true, (61259/500000)⟩⟩, ⟨.polynomial 117, [54, 47, 78, 17, 31, 53, 63], ⟨568, true, (137/625)⟩⟩, ⟨.polynomial 109, [29, 75, 24, 16, 83, 76, 58], ⟨379, true, (53661/500000)⟩⟩, ⟨.polynomial 35, [13, 41, 79], ⟨14, true, (130741/250000)⟩⟩]
def state77 : List Endpoint := [⟨14, true, (130741/250000)⟩, ⟨379, true, (53661/500000)⟩, ⟨568, true, (137/625)⟩, ⟨157, true, (61259/500000)⟩, ⟨234, true, (217349/1000000)⟩, ⟨257, true, (76333/500000)⟩, ⟨56, true, (99779/500000)⟩, ⟨279, true, (104043/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 40, [47, 89, 11], ⟨18, true, (17351/40000)⟩⟩, ⟨.polynomial 41, [53, 29, 83], ⟨123, true, (87189/200000)⟩⟩, ⟨.polynomial 42, [89, 88, 12], ⟨245, true, (201243/500000)⟩⟩, ⟨.polynomial 101, [71, 90, 31], ⟨146, false, (71897/125000)⟩⟩, ⟨.polynomial 113, [58, 11, 22], ⟨249, true, (11453/15625)⟩⟩, ⟨.polynomial 113, [59, 71, 12], ⟨479, false, (281793/1000000)⟩⟩, ⟨.polynomial 43, [92, 26, 8], ⟨258, true, (54241/125000)⟩⟩, ⟨.polynomial 44, [12, 14, 55], ⟨259, true, (99157/200000)⟩⟩]
def state78 : List Endpoint := [⟨259, true, (99157/200000)⟩, ⟨258, true, (54241/125000)⟩, ⟨479, false, (281793/1000000)⟩, ⟨249, true, (11453/15625)⟩, ⟨146, false, (71897/125000)⟩, ⟨245, true, (201243/500000)⟩, ⟨123, true, (87189/200000)⟩, ⟨18, true, (17351/40000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 45, [36, 28, 19], ⟨128, true, (469577/1000000)⟩⟩, ⟨.polynomial 110, [62, 29, 60], ⟨278, true, (390847/1000000)⟩⟩, ⟨.polynomial 46, [30, 37, 60], ⟨289, true, (247097/500000)⟩⟩, ⟨.polynomial 118, [30, 50, 91], ⟨134, true, (573349/1000000)⟩⟩, ⟨.polynomial 48, [92, 29, 24], ⟨148, true, (520151/1000000)⟩⟩, ⟨.polynomial 50, [31, 72, 90], ⟨478, false, (57517/125000)⟩⟩, ⟨.polynomial 50, [31, 32, 91], ⟨489, true, (485939/1000000)⟩⟩, ⟨.polynomial 51, [18, 23, 27], ⟨158, true, (3899/8000)⟩⟩]
def state79 : List Endpoint := [⟨158, true, (3899/8000)⟩, ⟨489, true, (485939/1000000)⟩, ⟨478, false, (57517/125000)⟩, ⟨148, true, (520151/1000000)⟩, ⟨134, true, (573349/1000000)⟩, ⟨289, true, (247097/500000)⟩, ⟨278, true, (390847/1000000)⟩, ⟨128, true, (469577/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 103, [3, 12], ⟨468, true, (227699/1000000)⟩⟩, ⟨.polynomial 104, [63, 60], ⟨168, false, (346139/1000000)⟩⟩, ⟨.polynomial 105, [42], ⟨134, false, (870863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [94, 2, 108, 111, 110, 64, 27], ⟨567, true, (106521/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [94, 23, 62, 111, 115, 17, 58], ⟨247, true, (48559/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [95, 24, 63, 112, 114, 107, 49], ⟨267, true, (109249/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [96, 25, 64, 113, 114, 32, 52], ⟨467, true, (180157/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [96, 25, 112, 29, 113, 102, 38], ⟨169, true, (107711/1000000)⟩⟩]
def state80 : List Endpoint := [⟨169, true, (107711/1000000)⟩, ⟨467, true, (180157/1000000)⟩, ⟨267, true, (109249/1000000)⟩, ⟨247, true, (48559/125000)⟩, ⟨567, true, (106521/1000000)⟩, ⟨134, false, (870863/1000000)⟩, ⟨168, false, (346139/1000000)⟩, ⟨468, true, (227699/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [96, 35, 113, 71, 120, 22, 112], ⟨236, true, (33839/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [94, 107, 53, 0, 18, 108, 9], ⟨568, true, (110961/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [95, 108, 54, 1, 16, 75, 38], ⟨678, true, (82163/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [96, 109, 55, 2, 34, 28, 105], ⟨679, true, (113737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [97, 110, 56, 3, 17, 44, 43], ⟨689, true, (190233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [97, 59, 57, 116, 117, 114, 55], ⟨368, true, (6129/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [98, 110, 71, 9, 98], ⟨127, false, (395023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [99, 111, 72, 10, 97, 54], ⟨279, false, (21699/62500)⟩⟩]
def state81 : List Endpoint := [⟨279, false, (21699/62500)⟩, ⟨127, false, (395023/1000000)⟩, ⟨368, true, (6129/62500)⟩, ⟨689, true, (190233/1000000)⟩, ⟨679, true, (113737/1000000)⟩, ⟨678, true, (82163/500000)⟩, ⟨568, true, (110961/500000)⟩, ⟨236, true, (33839/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨279, false, (21699/62500)⟩, ⟨127, false, (395023/1000000)⟩, ⟨368, true, (6129/62500)⟩, ⟨689, true, (190233/1000000)⟩, ⟨679, true, (113737/1000000)⟩, ⟨678, true, (82163/500000)⟩, ⟨568, true, (110961/500000)⟩, ⟨236, true, (33839/250000)⟩, ⟨169, true, (107711/1000000)⟩, ⟨467, true, (180157/1000000)⟩, ⟨267, true, (109249/1000000)⟩, ⟨247, true, (48559/125000)⟩, ⟨567, true, (106521/1000000)⟩, ⟨134, false, (870863/1000000)⟩, ⟨168, false, (346139/1000000)⟩, ⟨468, true, (227699/1000000)⟩, ⟨489, true, (485939/1000000)⟩, ⟨478, false, (57517/125000)⟩, ⟨148, true, (520151/1000000)⟩, ⟨134, true, (573349/1000000)⟩, ⟨128, true, (469577/1000000)⟩, ⟨259, true, (99157/200000)⟩, ⟨479, false, (281793/1000000)⟩, ⟨249, true, (11453/15625)⟩, ⟨245, true, (201243/500000)⟩, ⟨18, true, (17351/40000)⟩, ⟨14, true, (130741/250000)⟩, ⟨157, true, (61259/500000)⟩, ⟨234, true, (217349/1000000)⟩, ⟨257, true, (76333/500000)⟩, ⟨279, true, (104043/500000)⟩, ⟨346, true, (7789/40000)⟩, ⟨168, true, (13953/100000)⟩, ⟨369, true, (118577/1000000)⟩, ⟨47, true, (214773/1000000)⟩, ⟨478, true, (254649/1000000)⟩, ⟨479, true, (13829/100000)⟩, ⟨347, true, (69933/250000)⟩, ⟨268, true, (1902/15625)⟩, ⟨149, true, (104333/1000000)⟩, ⟨139, true, (779/5000)⟩, ⟨129, true, (3373/31250)⟩, ⟨138, true, (35183/250000)⟩, ⟨146, true, (212899/500000)⟩, ⟨247, false, (519227/1000000)⟩, ⟨78, true, (392381/1000000)⟩, ⟨124, true, (154031/200000)⟩, ⟨167, true, (154771/1000000)⟩, ⟨127, true, (66067/250000)⟩, ⟨17, true, (215191/1000000)⟩, ⟨27, true, (141847/1000000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 26, 27, 29, 31, 32, 35, 36, 37, 39, 41, 43, 45, 46, 49, 50, 51, 52, 53, 54, 55, 58, 62, 67, 68, 70, 72, 73, 74, 76, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 72, 48, 11, 79, 76, 42], ⟨378, true, (22831/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [61, 73, 49, 12, 61], ⟨147, false, (44751/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 74, 50, 13, 23, 75, 73], ⟨579, true, (135737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [63, 75, 51, 14, 23, 55], ⟨178, false, (4524/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [48, 13, 14, 82, 89, 30, 53], ⟨16, true, (205353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [49, 14, 15, 83, 51, 53], ⟨126, true, (209379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [50, 15, 16, 84, 29, 36], ⟨269, true, (191497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [51, 16, 17, 85, 67, 5], ⟨146, false, (14379/25000)⟩⟩]
def state82 : List Endpoint := [⟨146, false, (14379/25000)⟩, ⟨269, true, (191497/1000000)⟩, ⟨126, true, (209379/1000000)⟩, ⟨16, true, (205353/1000000)⟩, ⟨178, false, (4524/15625)⟩, ⟨579, true, (135737/1000000)⟩, ⟨147, false, (44751/200000)⟩, ⟨378, true, (22831/200000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,8, false⟩, [52, 17, 18, 86, 67, 25], ⟨468, false, (485327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [53, 18, 19, 87, 67, 31], ⟨469, false, (146389/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [54, 19, 20, 88, 11, 82], ⟨167, false, (221587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [55, 20, 21, 89, 64, 27, 80], ⟨689, false, (416181/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [70, 48, 42, 23, 36, 85], ⟨457, true, (104721/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [69, 19, 51, 90, 63, 95, 58], ⟨67, true, (140079/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 61, 23, 86, 100, 99, 98], ⟨27, true, (143051/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 6,8, true⟩, [5, 19, 51, 24, 6, 3], ⟨678, false, (174717/500000)⟩⟩]
def state83 : List Endpoint := [⟨678, false, (174717/500000)⟩, ⟨27, true, (143051/1000000)⟩, ⟨67, true, (140079/1000000)⟩, ⟨457, true, (104721/1000000)⟩, ⟨689, false, (416181/1000000)⟩, ⟨167, false, (221587/1000000)⟩, ⟨469, false, (146389/250000)⟩, ⟨468, false, (485327/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [67, 85, 52, 51, 42, 41, 97], ⟨17, true, (218989/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [68, 86, 53, 52, 63, 37, 58], ⟨127, true, (134669/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [69, 87, 54, 53, 37, 60, 58], ⟨137, true, (20447/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [70, 88, 55, 54, 50, 21, 52], ⟨367, true, (5931/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [71, 89, 56, 55, 63, 52, 28], ⟨167, true, (156859/1000000)⟩⟩, ⟨.polynomial 54, [31, 0], ⟨124, true, (386479/500000)⟩⟩, ⟨.polynomial 88, [56, 5, 94], ⟨14, true, (263381/500000)⟩⟩, ⟨.polynomial 62, [9, 103, 28], ⟨78, true, (79481/200000)⟩⟩]
def state84 : List Endpoint := [⟨78, true, (79481/200000)⟩, ⟨14, true, (263381/500000)⟩, ⟨124, true, (386479/500000)⟩, ⟨167, true, (156859/1000000)⟩, ⟨367, true, (5931/50000)⟩, ⟨137, true, (20447/100000)⟩, ⟨127, true, (134669/500000)⟩, ⟨17, true, (218989/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨78, true, (79481/200000)⟩, ⟨14, true, (263381/500000)⟩, ⟨124, true, (386479/500000)⟩, ⟨167, true, (156859/1000000)⟩, ⟨367, true, (5931/50000)⟩, ⟨137, true, (20447/100000)⟩, ⟨127, true, (134669/500000)⟩, ⟨17, true, (218989/1000000)⟩, ⟨678, false, (174717/500000)⟩, ⟨27, true, (143051/1000000)⟩, ⟨457, true, (104721/1000000)⟩, ⟨167, false, (221587/1000000)⟩, ⟨269, true, (191497/1000000)⟩, ⟨126, true, (209379/1000000)⟩, ⟨16, true, (205353/1000000)⟩, ⟨178, false, (4524/15625)⟩, ⟨579, true, (135737/1000000)⟩, ⟨378, true, (22831/200000)⟩, ⟨279, false, (21699/62500)⟩, ⟨127, false, (395023/1000000)⟩, ⟨368, true, (6129/62500)⟩, ⟨689, true, (190233/1000000)⟩, ⟨678, true, (82163/500000)⟩, ⟨568, true, (110961/500000)⟩, ⟨236, true, (33839/250000)⟩, ⟨169, true, (107711/1000000)⟩, ⟨467, true, (180157/1000000)⟩, ⟨267, true, (109249/1000000)⟩, ⟨247, true, (48559/125000)⟩, ⟨567, true, (106521/1000000)⟩, ⟨134, false, (870863/1000000)⟩, ⟨168, false, (346139/1000000)⟩, ⟨468, true, (227699/1000000)⟩, ⟨489, true, (485939/1000000)⟩, ⟨148, true, (520151/1000000)⟩, ⟨245, true, (201243/500000)⟩, ⟨157, true, (61259/500000)⟩, ⟨234, true, (217349/1000000)⟩, ⟨257, true, (76333/500000)⟩, ⟨279, true, (104043/500000)⟩, ⟨479, true, (13829/100000)⟩, ⟨347, true, (69933/250000)⟩, ⟨268, true, (1902/15625)⟩, ⟨149, true, (104333/1000000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (13102449573/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 48, 51, 52, 53, 54, 60, 61, 62, 63, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 65, [24, 13, 66], ⟨123, true, (87547/200000)⟩⟩, ⟨.polynomial 66, [25, 28, 5], ⟨237, true, (14529/40000)⟩⟩, ⟨.polynomial 68, [54, 8, 66], ⟨247, false, (514157/1000000)⟩⟩, ⟨.polynomial 111, [0, 73, 30], ⟨467, false, (77977/250000)⟩⟩, ⟨.polynomial 119, [32, 43, 44], ⟨249, true, (11482/15625)⟩⟩, ⟨.polynomial 69, [43, 11, 41], ⟨125, true, (272261/500000)⟩⟩, ⟨.polynomial 70, [75, 48, 29], ⟨258, true, (8733/20000)⟩⟩, ⟨.polynomial 71, [45, 46, 23], ⟨259, true, (496489/1000000)⟩⟩]
def state85 : List Endpoint := [⟨259, true, (496489/1000000)⟩, ⟨258, true, (8733/20000)⟩, ⟨125, true, (272261/500000)⟩, ⟨249, true, (11482/15625)⟩, ⟨467, false, (77977/250000)⟩, ⟨247, false, (514157/1000000)⟩, ⟨237, true, (14529/40000)⟩, ⟨123, true, (87547/200000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 72, [35, 50, 30], ⟨278, true, (395303/1000000)⟩⟩, ⟨.polynomial 73, [51, 21, 30], ⟨289, true, (251729/500000)⟩⟩, ⟨.polynomial 90, [51, 15, 74], ⟨134, true, (288601/500000)⟩⟩, ⟨.polynomial 91, [75, 37, 14], ⟨146, true, (6719/15625)⟩⟩, ⟨.polynomial 92, [48, 41, 15], ⟨156, true, (192949/500000)⟩⟩, ⟨.polynomial 78, [15, 40, 83, 19, 10], ⟨126, true, (53239/250000)⟩⟩, ⟨.polynomial 93, [84, 53, 9, 41, 11], ⟨269, true, (9689/50000)⟩⟩, ⟨.polynomial 6, [14, 83, 86, 4, 70], ⟨138, true, (17877/125000)⟩⟩]
def state86 : List Endpoint := [⟨138, true, (17877/125000)⟩, ⟨269, true, (9689/50000)⟩, ⟨126, true, (53239/250000)⟩, ⟨156, true, (192949/500000)⟩, ⟨146, true, (6719/15625)⟩, ⟨134, true, (288601/500000)⟩, ⟨289, true, (251729/500000)⟩, ⟨278, true, (395303/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 114, [53, 50, 18, 84, 46], ⟨248, true, (212363/1000000)⟩⟩, ⟨.polynomial 94, [52, 60, 19, 82, 67], ⟨145, true, (32481/250000)⟩⟩, ⟨.polynomial 9, [95, 61, 91, 20, 78], ⟨129, true, (1693/15625)⟩⟩, ⟨.polynomial 95, [18, 81, 0, 24, 38], ⟨139, true, (7957/50000)⟩⟩, ⟨.polynomial 106, [22, 83, 1, 2, 69], ⟨149, true, (104821/1000000)⟩⟩, ⟨.polynomial 112, [91, 43, 48, 53, 17], ⟨268, true, (103/800)⟩⟩, ⟨.polynomial 96, [20, 86, 50, 27, 41], ⟨347, true, (4478/15625)⟩⟩, ⟨.polynomial 97, [51, 85, 62, 87, 42], ⟨479, true, (140447/1000000)⟩⟩]
def state87 : List Endpoint := [⟨479, true, (140447/1000000)⟩, ⟨347, true, (4478/15625)⟩, ⟨268, true, (103/800)⟩, ⟨149, true, (104821/1000000)⟩, ⟨139, true, (7957/50000)⟩, ⟨129, true, (1693/15625)⟩, ⟨145, true, (32481/250000)⟩, ⟨248, true, (212363/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 11, [52, 85, 15, 0, 42], ⟨478, true, (65993/250000)⟩⟩, ⟨.polynomial 120, [31, 86, 16, 87, 40], ⟨279, true, (42697/200000)⟩⟩, ⟨.polynomial 120, [32, 87, 17, 88, 44], ⟨178, true, (178037/1000000)⟩⟩, ⟨.polynomial 115, [98, 60, 17, 95, 78], ⟨389, true, (139417/1000000)⟩⟩, ⟨.polynomial 80, [9, 89, 18, 90, 46], ⟨189, true, (32777/200000)⟩⟩, ⟨.polynomial 81, [64, 36, 11, 38, 31, 103, 78], ⟨47, true, (108897/500000)⟩⟩, ⟨.polynomial 116, [96, 25, 55, 67, 10, 100, 82], ⟨369, true, (24313/200000)⟩⟩, ⟨.polynomial 18, [97, 24, 51, 25, 15, 100, 85], ⟨168, true, (35627/250000)⟩⟩]
def state88 : List Endpoint := [⟨168, true, (35627/250000)⟩, ⟨369, true, (24313/200000)⟩, ⟨47, true, (108897/500000)⟩, ⟨189, true, (32777/200000)⟩, ⟨389, true, (139417/1000000)⟩, ⟨178, true, (178037/1000000)⟩, ⟨279, true, (42697/200000)⟩, ⟨478, true, (65993/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 22, [67, 98, 101, 21, 102, 99, 85], ⟨456, true, (54561/250000)⟩⟩, ⟨.polynomial 83, [35, 53, 67, 57, 16, 99, 79], ⟨346, true, (199491/1000000)⟩⟩, ⟨.polynomial 121, [72, 67, 25, 99, 27, 10, 84], ⟨578, true, (3931/20000)⟩⟩, ⟨.polynomial 99, [113, 22, 36, 104, 112, 2, 87], ⟨56, true, (40377/200000)⟩⟩, ⟨.polynomial 28, [114, 72, 38, 110, 113, 46, 96], ⟨257, true, (38449/250000)⟩⟩, ⟨.polynomial 108, [105, 23, 20, 103, 108, 25, 68], ⟨234, true, (229809/1000000)⟩⟩, ⟨.polynomial 85, [73, 100, 103, 44, 30, 102, 88], ⟨157, true, (123963/1000000)⟩⟩, ⟨.polynomial 117, [74, 60, 104, 17, 31, 71, 89], ⟨568, true, (45999/200000)⟩⟩]
def state89 : List Endpoint := [⟨568, true, (45999/200000)⟩, ⟨157, true, (123963/1000000)⟩, ⟨234, true, (229809/1000000)⟩, ⟨257, true, (38449/250000)⟩, ⟨56, true, (40377/200000)⟩, ⟨578, true, (3931/20000)⟩, ⟨346, true, (199491/1000000)⟩, ⟨456, true, (54561/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨568, true, (45999/200000)⟩, ⟨157, true, (123963/1000000)⟩, ⟨234, true, (229809/1000000)⟩, ⟨257, true, (38449/250000)⟩, ⟨56, true, (40377/200000)⟩, ⟨578, true, (3931/20000)⟩, ⟨346, true, (199491/1000000)⟩, ⟨456, true, (54561/250000)⟩, ⟨168, true, (35627/250000)⟩, ⟨369, true, (24313/200000)⟩, ⟨47, true, (108897/500000)⟩, ⟨189, true, (32777/200000)⟩, ⟨389, true, (139417/1000000)⟩, ⟨178, true, (178037/1000000)⟩, ⟨279, true, (42697/200000)⟩, ⟨478, true, (65993/250000)⟩, ⟨479, true, (140447/1000000)⟩, ⟨347, true, (4478/15625)⟩, ⟨268, true, (103/800)⟩, ⟨149, true, (104821/1000000)⟩, ⟨139, true, (7957/50000)⟩, ⟨129, true, (1693/15625)⟩, ⟨145, true, (32481/250000)⟩, ⟨138, true, (17877/125000)⟩, ⟨269, true, (9689/50000)⟩, ⟨126, true, (53239/250000)⟩, ⟨146, true, (6719/15625)⟩, ⟨247, false, (514157/1000000)⟩, ⟨78, true, (79481/200000)⟩, ⟨124, true, (386479/500000)⟩, ⟨167, true, (156859/1000000)⟩, ⟨137, true, (20447/100000)⟩, ⟨127, true, (134669/500000)⟩, ⟨17, true, (218989/1000000)⟩, ⟨678, false, (174717/500000)⟩, ⟨27, true, (143051/1000000)⟩, ⟨457, true, (104721/1000000)⟩, ⟨167, false, (221587/1000000)⟩, ⟨16, true, (205353/1000000)⟩, ⟨579, true, (135737/1000000)⟩, ⟨378, true, (22831/200000)⟩, ⟨689, true, (190233/1000000)⟩, ⟨678, true, (82163/500000)⟩, ⟨236, true, (33839/250000)⟩, ⟨267, true, (109249/1000000)⟩, ⟨247, true, (48559/125000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 37, 40, 42, 43, 45, 46, 47, 48, 49, 50, 51, 54, 56, 57, 61, 62, 64, 67, 68, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 35, [10, 33, 64], ⟨14, true, (529783/1000000)⟩⟩, ⟨.polynomial 40, [39, 73, 9], ⟨18, true, (440861/1000000)⟩⟩, ⟨.polynomial 41, [45, 27, 68], ⟨123, true, (13791/31250)⟩⟩, ⟨.polynomial 42, [73, 72, 10], ⟨245, true, (101061/250000)⟩⟩, ⟨.polynomial 101, [56, 74, 29], ⟨146, false, (570539/1000000)⟩⟩, ⟨.polynomial 113, [50, 19, 21], ⟨249, true, (185601/250000)⟩⟩, ⟨.polynomial 43, [75, 24, 6], ⟨258, true, (90349/200000)⟩⟩, ⟨.polynomial 44, [10, 21, 46], ⟨259, true, (251509/500000)⟩⟩]
def state90 : List Endpoint := [⟨259, true, (251509/500000)⟩, ⟨258, true, (90349/200000)⟩, ⟨249, true, (185601/250000)⟩, ⟨146, false, (570539/1000000)⟩, ⟨245, true, (101061/250000)⟩, ⟨123, true, (13791/31250)⟩, ⟨18, true, (440861/1000000)⟩, ⟨14, true, (529783/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 45, [33, 26, 16], ⟨128, true, (242107/500000)⟩⟩, ⟨.polynomial 110, [53, 27, 51], ⟨278, true, (16093/40000)⟩⟩, ⟨.polynomial 46, [28, 34, 51], ⟨289, true, (512763/1000000)⟩⟩, ⟨.polynomial 118, [28, 42, 75], ⟨134, true, (292031/500000)⟩⟩, ⟨.polynomial 48, [76, 27, 25], ⟨148, true, (535009/1000000)⟩⟩, ⟨.polynomial 50, [28, 29, 74], ⟨489, true, (497419/1000000)⟩⟩, ⟨.polynomial 103, [1, 9], ⟨468, true, (59157/250000)⟩⟩, ⟨.polynomial 104, [52, 49], ⟨168, false, (336543/1000000)⟩⟩]
def state91 : List Endpoint := [⟨168, false, (336543/1000000)⟩, ⟨468, true, (59157/250000)⟩, ⟨489, true, (497419/1000000)⟩, ⟨148, true, (535009/1000000)⟩, ⟨134, true, (292031/500000)⟩, ⟨289, true, (512763/1000000)⟩, ⟨278, true, (16093/40000)⟩, ⟨128, true, (242107/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 105, [38], ⟨134, false, (217519/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [76, 2, 89, 92, 91, 53, 22], ⟨567, true, (26809/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [76, 19, 51, 92, 96, 14, 47], ⟨247, true, (390161/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 20, 52, 93, 95, 88, 44], ⟨267, true, (109903/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [78, 21, 53, 94, 95, 27, 46], ⟨467, true, (91023/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [78, 21, 93, 25, 94, 84, 32], ⟨169, true, (109327/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [78, 30, 94, 60, 101, 19, 93], ⟨236, true, (136019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [76, 89, 48, 0, 13, 63, 36], ⟨678, true, (167927/1000000)⟩⟩]
def state92 : List Endpoint := [⟨678, true, (167927/1000000)⟩, ⟨236, true, (136019/1000000)⟩, ⟨169, true, (109327/1000000)⟩, ⟨467, true, (91023/500000)⟩, ⟨267, true, (109903/1000000)⟩, ⟨247, true, (390161/1000000)⟩, ⟨567, true, (26809/250000)⟩, ⟨134, false, (217519/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [77, 90, 49, 1, 13, 36, 35], ⟨689, true, (49267/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 51, 50, 95, 96, 93, 48], ⟨368, true, (49153/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [78, 90, 58, 7, 78], ⟨127, false, (196667/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [79, 91, 59, 8, 78, 48], ⟨279, false, (172551/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 92, 60, 9, 99, 96, 51], ⟨378, true, (1801/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [81, 93, 61, 10, 81], ⟨147, false, (54249/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [82, 94, 62, 11, 22, 95, 93], ⟨579, true, (17063/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [83, 95, 63, 12, 22, 78], ⟨178, false, (71633/250000)⟩⟩]
def state93 : List Endpoint := [⟨178, false, (71633/250000)⟩, ⟨579, true, (17063/125000)⟩, ⟨147, false, (54249/250000)⟩, ⟨378, true, (1801/15625)⟩, ⟨279, false, (172551/500000)⟩, ⟨127, false, (196667/500000)⟩, ⟨368, true, (49153/500000)⟩, ⟨689, true, (49267/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [59, 11, 12, 102, 109, 31, 65], ⟨16, true, (3268/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [60, 12, 13, 103, 62, 65], ⟨126, true, (10697/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [61, 13, 14, 104, 28, 48], ⟨269, true, (98653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [62, 14, 15, 105, 87, 5], ⟨146, false, (142463/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [87, 52, 50, 17, 32, 101], ⟨457, true, (26543/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [86, 37, 55, 106, 72, 111, 65], ⟨67, true, (17683/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 68, 17, 102, 116, 115, 114], ⟨27, true, (72099/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [85, 100, 55, 54, 38, 37, 112], ⟨17, true, (222409/1000000)⟩⟩]
def state94 : List Endpoint := [⟨17, true, (222409/1000000)⟩, ⟨27, true, (72099/500000)⟩, ⟨67, true, (17683/125000)⟩, ⟨457, true, (26543/250000)⟩, ⟨146, false, (142463/250000)⟩, ⟨269, true, (98653/500000)⟩, ⟨126, true, (10697/50000)⟩, ⟨16, true, (3268/15625)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨17, true, (222409/1000000)⟩, ⟨27, true, (72099/500000)⟩, ⟨67, true, (17683/125000)⟩, ⟨457, true, (26543/250000)⟩, ⟨269, true, (98653/500000)⟩, ⟨126, true, (10697/50000)⟩, ⟨16, true, (3268/15625)⟩, ⟨178, false, (71633/250000)⟩, ⟨579, true, (17063/125000)⟩, ⟨378, true, (1801/15625)⟩, ⟨279, false, (172551/500000)⟩, ⟨127, false, (196667/500000)⟩, ⟨368, true, (49153/500000)⟩, ⟨689, true, (49267/250000)⟩, ⟨678, true, (167927/1000000)⟩, ⟨236, true, (136019/1000000)⟩, ⟨169, true, (109327/1000000)⟩, ⟨467, true, (91023/500000)⟩, ⟨267, true, (109903/1000000)⟩, ⟨247, true, (390161/1000000)⟩, ⟨567, true, (26809/250000)⟩, ⟨134, false, (217519/250000)⟩, ⟨168, false, (336543/1000000)⟩, ⟨468, true, (59157/250000)⟩, ⟨489, true, (497419/1000000)⟩, ⟨148, true, (535009/1000000)⟩, ⟨134, true, (292031/500000)⟩, ⟨128, true, (242107/500000)⟩, ⟨258, true, (90349/200000)⟩, ⟨245, true, (101061/250000)⟩, ⟨157, true, (123963/1000000)⟩, ⟨234, true, (229809/1000000)⟩, ⟨257, true, (38449/250000)⟩, ⟨346, true, (199491/1000000)⟩, ⟨168, true, (35627/250000)⟩, ⟨369, true, (24313/200000)⟩, ⟨47, true, (108897/500000)⟩, ⟨279, true, (42697/200000)⟩, ⟨478, true, (65993/250000)⟩, ⟨479, true, (140447/1000000)⟩, ⟨347, true, (4478/15625)⟩, ⟨268, true, (103/800)⟩, ⟨149, true, (104821/1000000)⟩, ⟨139, true, (7957/50000)⟩, ⟨129, true, (1693/15625)⟩, ⟨138, true, (17877/125000)⟩, ⟨146, true, (6719/15625)⟩, ⟨124, true, (386479/500000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 33, 36, 41, 42, 43, 46, 48, 49, 50, 54, 55, 56, 57, 58, 59, 60, 61, 63, 66, 69, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [48, 63, 39, 38, 47, 27, 44], ⟨127, true, (68523/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [49, 64, 40, 39, 27, 46, 44], ⟨137, true, (104247/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [50, 65, 41, 40, 35, 14, 37], ⟨367, true, (24159/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [51, 66, 42, 41, 49, 37, 19], ⟨167, true, (159201/1000000)⟩⟩, ⟨.polynomial 54, [22, 0], ⟨124, true, (387977/500000)⟩⟩, ⟨.polynomial 88, [41, 5, 71], ⟨14, true, (533203/1000000)⟩⟩, ⟨.polynomial 62, [8, 80, 20], ⟨78, true, (402391/1000000)⟩⟩, ⟨.polynomial 65, [22, 12, 75], ⟨123, true, (442959/1000000)⟩⟩]
def state95 : List Endpoint := [⟨123, true, (442959/1000000)⟩, ⟨78, true, (402391/1000000)⟩, ⟨14, true, (533203/1000000)⟩, ⟨124, true, (387977/500000)⟩, ⟨167, true, (159201/1000000)⟩, ⟨367, true, (24159/200000)⟩, ⟨137, true, (104247/500000)⟩, ⟨127, true, (68523/250000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 66, [23, 26, 5], ⟨237, true, (366717/1000000)⟩⟩, ⟨.polynomial 68, [63, 8, 75], ⟨247, false, (509403/1000000)⟩⟩, ⟨.polynomial 111, [0, 82, 28], ⟨467, false, (613/2000)⟩⟩, ⟨.polynomial 119, [30, 48, 50], ⟨249, true, (744093/1000000)⟩⟩, ⟨.polynomial 69, [44, 11, 42], ⟨125, true, (551851/1000000)⟩⟩, ⟨.polynomial 71, [45, 50, 21], ⟨259, true, (100757/200000)⟩⟩, ⟨.polynomial 72, [32, 55, 28], ⟨278, true, (20329/50000)⟩⟩, ⟨.polynomial 73, [56, 19, 28], ⟨289, true, (130781/250000)⟩⟩]
def state96 : List Endpoint := [⟨289, true, (130781/250000)⟩, ⟨278, true, (20329/50000)⟩, ⟨259, true, (100757/200000)⟩, ⟨125, true, (551851/1000000)⟩, ⟨249, true, (744093/1000000)⟩, ⟨467, false, (613/2000)⟩, ⟨247, false, (509403/1000000)⟩, ⟨237, true, (366717/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 90, [56, 14, 82], ⟨134, true, (294043/500000)⟩⟩, ⟨.polynomial 91, [83, 34, 13], ⟨146, true, (434247/1000000)⟩⟩, ⟨.polynomial 92, [48, 38, 14], ⟨156, true, (244/625)⟩⟩, ⟨.polynomial 78, [14, 37, 91, 18, 9], ⟨126, true, (217451/1000000)⟩⟩, ⟨.polynomial 6, [12, 90, 93, 3, 77], ⟨138, true, (29057/200000)⟩⟩, ⟨.polynomial 114, [52, 46, 16, 91, 42], ⟨248, true, (28031/125000)⟩⟩, ⟨.polynomial 94, [51, 64, 17, 89, 75], ⟨145, true, (32669/250000)⟩⟩, ⟨.polynomial 9, [102, 65, 98, 18, 85], ⟨129, true, (54391/500000)⟩⟩]
def state97 : List Endpoint := [⟨129, true, (54391/500000)⟩, ⟨145, true, (32669/250000)⟩, ⟨248, true, (28031/125000)⟩, ⟨138, true, (29057/200000)⟩, ⟨126, true, (217451/1000000)⟩, ⟨156, true, (244/625)⟩, ⟨146, true, (434247/1000000)⟩, ⟨134, true, (294043/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 95, [16, 88, 0, 22, 35], ⟨139, true, (32479/200000)⟩⟩, ⟨.polynomial 112, [97, 39, 43, 48, 14], ⟨268, true, (67901/500000)⟩⟩, ⟨.polynomial 96, [17, 92, 45, 24, 37], ⟨347, true, (146759/500000)⟩⟩, ⟨.polynomial 122, [46, 23, 45, 93, 38], ⟨467, true, (91951/500000)⟩⟩, ⟨.polynomial 97, [47, 92, 65, 94, 39], ⟨479, true, (71363/500000)⟩⟩, ⟨.polynomial 11, [48, 92, 14, 0, 39], ⟨478, true, (136647/500000)⟩⟩, ⟨.polynomial 120, [29, 93, 15, 94, 37], ⟨279, true, (110463/500000)⟩⟩, ⟨.polynomial 120, [30, 94, 16, 95, 41], ⟨178, true, (183431/1000000)⟩⟩]
def state98 : List Endpoint := [⟨178, true, (183431/1000000)⟩, ⟨279, true, (110463/500000)⟩, ⟨478, true, (136647/500000)⟩, ⟨479, true, (71363/500000)⟩, ⟨467, true, (91951/500000)⟩, ⟨347, true, (146759/500000)⟩, ⟨268, true, (67901/500000)⟩, ⟨139, true, (32479/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨178, true, (183431/1000000)⟩, ⟨279, true, (110463/500000)⟩, ⟨478, true, (136647/500000)⟩, ⟨479, true, (71363/500000)⟩, ⟨467, true, (91951/500000)⟩, ⟨347, true, (146759/500000)⟩, ⟨268, true, (67901/500000)⟩, ⟨139, true, (32479/200000)⟩, ⟨129, true, (54391/500000)⟩, ⟨145, true, (32669/250000)⟩, ⟨248, true, (28031/125000)⟩, ⟨138, true, (29057/200000)⟩, ⟨126, true, (217451/1000000)⟩, ⟨156, true, (244/625)⟩, ⟨146, true, (434247/1000000)⟩, ⟨134, true, (294043/500000)⟩, ⟨289, true, (130781/250000)⟩, ⟨278, true, (20329/50000)⟩, ⟨259, true, (100757/200000)⟩, ⟨125, true, (551851/1000000)⟩, ⟨249, true, (744093/1000000)⟩, ⟨247, false, (509403/1000000)⟩, ⟨78, true, (402391/1000000)⟩, ⟨14, true, (533203/1000000)⟩, ⟨124, true, (387977/500000)⟩, ⟨167, true, (159201/1000000)⟩, ⟨137, true, (104247/500000)⟩, ⟨127, true, (68523/250000)⟩, ⟨17, true, (222409/1000000)⟩, ⟨27, true, (72099/500000)⟩, ⟨457, true, (26543/250000)⟩, ⟨16, true, (3268/15625)⟩, ⟨579, true, (17063/125000)⟩, ⟨378, true, (1801/15625)⟩, ⟨279, false, (172551/500000)⟩, ⟨368, true, (49153/500000)⟩, ⟨689, true, (49267/250000)⟩, ⟨678, true, (167927/1000000)⟩, ⟨236, true, (136019/1000000)⟩, ⟨267, true, (109903/1000000)⟩, ⟨168, false, (336543/1000000)⟩, ⟨468, true, (59157/250000)⟩, ⟨489, true, (497419/1000000)⟩, ⟨258, true, (90349/200000)⟩, ⟨245, true, (101061/250000)⟩, ⟨157, true, (123963/1000000)⟩, ⟨257, true, (38449/250000)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35712199/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 27, 28, 30, 31, 32, 33, 35, 38, 40, 41, 42, 44, 45, 46, 47, 50, 54, 55, 56, 60, 61, 62, 64, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 12, [20, 63, 8, 65, 49], ⟨149, true, (13167/125000)⟩⟩, ⟨.polynomial 80, [9, 62, 17, 63, 35], ⟨189, true, (170289/1000000)⟩⟩, ⟨.polynomial 81, [46, 30, 11, 31, 26, 76, 53], ⟨47, true, (220603/1000000)⟩⟩, ⟨.polynomial 18, [69, 46, 38, 22, 14, 72, 58], ⟨168, true, (18223/125000)⟩⟩, ⟨.polynomial 22, [48, 70, 73, 19, 74, 71, 58], ⟨456, true, (8801/40000)⟩⟩, ⟨.polynomial 121, [51, 47, 22, 70, 48, 8, 57], ⟨578, true, (203981/1000000)⟩⟩, ⟨.polynomial 99, [84, 19, 29, 75, 83, 1, 59], ⟨56, true, (20419/100000)⟩⟩, ⟨.polynomial 28, [85, 52, 31, 81, 84, 37, 67], ⟨257, true, (484/3125)⟩⟩]
def state99 : List Endpoint := [⟨257, true, (484/3125)⟩, ⟨56, true, (20419/100000)⟩, ⟨578, true, (203981/1000000)⟩, ⟨456, true, (8801/40000)⟩, ⟨168, true, (18223/125000)⟩, ⟨47, true, (220603/1000000)⟩, ⟨189, true, (170289/1000000)⟩, ⟨149, true, (13167/125000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 108, [76, 20, 18, 74, 79, 22, 48], ⟨234, true, (121029/500000)⟩⟩, ⟨.polynomial 85, [53, 71, 74, 36, 27, 73, 61], ⟨157, true, (31357/250000)⟩⟩, ⟨.polynomial 117, [54, 46, 75, 16, 28, 51, 62], ⟨568, true, (48261/200000)⟩⟩, ⟨.polynomial 109, [26, 72, 22, 14, 79, 73, 59], ⟨379, true, (111657/1000000)⟩⟩, ⟨.polynomial 35, [9, 40, 76], ⟨14, true, (134003/250000)⟩⟩, ⟨.polynomial 40, [44, 85, 9], ⟨18, true, (6999/15625)⟩⟩, ⟨.polynomial 41, [52, 26, 80], ⟨123, true, (44647/100000)⟩⟩, ⟨.polynomial 42, [85, 84, 10], ⟨245, true, (16241/40000)⟩⟩]
def state100 : List Endpoint := [⟨245, true, (16241/40000)⟩, ⟨123, true, (44647/100000)⟩, ⟨18, true, (6999/15625)⟩, ⟨14, true, (134003/250000)⟩, ⟨379, true, (111657/1000000)⟩, ⟨568, true, (48261/200000)⟩, ⟨157, true, (31357/250000)⟩, ⟨234, true, (121029/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 101, [69, 86, 28], ⟨146, false, (141511/250000)⟩⟩, ⟨.polynomial 44, [9, 18, 49], ⟨259, true, (51231/100000)⟩⟩, ⟨.polynomial 45, [30, 24, 14], ⟨128, true, (499037/1000000)⟩⟩, ⟨.polynomial 110, [58, 25, 56], ⟨278, true, (6463/15625)⟩⟩, ⟨.polynomial 118, [25, 46, 84], ⟨134, true, (148753/250000)⟩⟩, ⟨.polynomial 47, [85, 25, 46], ⟨146, true, (436103/1000000)⟩⟩, ⟨.polynomial 48, [86, 24, 22], ⟨148, true, (21989/40000)⟩⟩, ⟨.polynomial 103, [0, 6], ⟨468, true, (15347/62500)⟩⟩]
def state101 : List Endpoint := [⟨468, true, (15347/62500)⟩, ⟨148, true, (21989/40000)⟩, ⟨146, true, (436103/1000000)⟩, ⟨134, true, (148753/250000)⟩, ⟨278, true, (6463/15625)⟩, ⟨128, true, (499037/1000000)⟩, ⟨259, true, (51231/100000)⟩, ⟨146, false, (141511/250000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨468, true, (15347/62500)⟩, ⟨146, true, (436103/1000000)⟩, ⟨134, true, (148753/250000)⟩, ⟨278, true, (6463/15625)⟩, ⟨128, true, (499037/1000000)⟩, ⟨259, true, (51231/100000)⟩, ⟨245, true, (16241/40000)⟩, ⟨123, true, (44647/100000)⟩, ⟨18, true, (6999/15625)⟩, ⟨14, true, (134003/250000)⟩, ⟨379, true, (111657/1000000)⟩, ⟨568, true, (48261/200000)⟩, ⟨157, true, (31357/250000)⟩, ⟨234, true, (121029/500000)⟩, ⟨257, true, (484/3125)⟩, ⟨56, true, (20419/100000)⟩, ⟨578, true, (203981/1000000)⟩, ⟨456, true, (8801/40000)⟩, ⟨168, true, (18223/125000)⟩, ⟨189, true, (170289/1000000)⟩, ⟨149, true, (13167/125000)⟩, ⟨178, true, (183431/1000000)⟩, ⟨279, true, (110463/500000)⟩, ⟨478, true, (136647/500000)⟩, ⟨479, true, (71363/500000)⟩, ⟨268, true, (67901/500000)⟩, ⟨139, true, (32479/200000)⟩, ⟨129, true, (54391/500000)⟩, ⟨138, true, (29057/200000)⟩, ⟨126, true, (217451/1000000)⟩, ⟨247, false, (509403/1000000)⟩, ⟨78, true, (402391/1000000)⟩, ⟨124, true, (387977/500000)⟩, ⟨167, true, (159201/1000000)⟩, ⟨127, true, (68523/250000)⟩, ⟨17, true, (222409/1000000)⟩, ⟨27, true, (72099/500000)⟩, ⟨457, true, (26543/250000)⟩, ⟨16, true, (3268/15625)⟩, ⟨378, true, (1801/15625)⟩, ⟨489, false, (43560490149/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨258, false, (10352970909/12600200000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 30, 31, 32, 35, 36, 45, 46, 48, 49, 51, 52, 53, 54, 55, 57, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [50, 0, 62, 65, 64, 37, 16], ⟨567, true, (108333/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [50, 13, 36, 65, 69, 7, 33], ⟨247, true, (48979/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 14, 37, 66, 68, 61, 31], ⟨267, true, (13817/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 15, 38, 67, 68, 20, 4], ⟨467, true, (184153/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [52, 15, 66, 19, 67, 58, 23], ⟨169, true, (22201/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 23, 67, 43, 74, 12, 66], ⟨236, true, (8541/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [52, 63, 35, 0, 9, 45, 27], ⟨678, true, (171421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 64, 36, 1, 29, 17, 60], ⟨679, true, (117173/1000000)⟩⟩]
def state102 : List Endpoint := [⟨679, true, (117173/1000000)⟩, ⟨678, true, (171421/1000000)⟩, ⟨236, true, (8541/62500)⟩, ⟨169, true, (22201/200000)⟩, ⟨467, true, (184153/1000000)⟩, ⟨267, true, (13817/125000)⟩, ⟨247, true, (48979/125000)⟩, ⟨567, true, (108333/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [53, 9, 37, 68, 52, 35], ⟨269, false, (335849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [54, 64, 43, 7, 54], ⟨127, false, (391663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [55, 65, 44, 8, 55], ⟨147, false, (210571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 66, 45, 9, 16, 67, 65], ⟨579, true, (13749/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [57, 67, 46, 10, 16, 53], ⟨178, false, (70881/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [43, 9, 10, 73, 45, 47], ⟨126, true, (43683/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [44, 10, 11, 74, 59, 3], ⟨146, false, (70591/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [59, 39, 37, 13, 59], ⟨279, false, (341937/1000000)⟩⟩]
def state103 : List Endpoint := [⟨279, false, (341937/1000000)⟩, ⟨146, false, (70591/125000)⟩, ⟨126, true, (43683/200000)⟩, ⟨178, false, (70881/250000)⟩, ⟨579, true, (13749/100000)⟩, ⟨147, false, (210571/1000000)⟩, ⟨127, false, (391663/1000000)⟩, ⟨269, false, (335849/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [58, 27, 41, 75, 52, 80, 47], ⟨67, true, (71527/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 50, 13, 72, 85, 84, 83], ⟨27, true, (72717/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [58, 70, 42, 41, 27, 26, 81], ⟨17, true, (112927/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [59, 71, 43, 42, 51, 23, 46], ⟨127, true, (279077/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [60, 72, 44, 43, 22, 48, 46], ⟨137, true, (106269/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [61, 73, 45, 44, 22, 39, 16], ⟨167, true, (161911/1000000)⟩⟩, ⟨.polynomial 54, [19, 0], ⟨124, true, (779297/1000000)⟩⟩, ⟨.polynomial 58, [88, 85, 23], ⟨48, true, (6743/15625)⟩⟩]
def state104 : List Endpoint := [⟨48, true, (6743/15625)⟩, ⟨124, true, (779297/1000000)⟩, ⟨167, true, (161911/1000000)⟩, ⟨137, true, (106269/500000)⟩, ⟨127, true, (279077/1000000)⟩, ⟨17, true, (112927/500000)⟩, ⟨27, true, (72717/500000)⟩, ⟨67, true, (71527/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨48, true, (6743/15625)⟩, ⟨124, true, (779297/1000000)⟩, ⟨167, true, (161911/1000000)⟩, ⟨137, true, (106269/500000)⟩, ⟨127, true, (279077/1000000)⟩, ⟨17, true, (112927/500000)⟩, ⟨27, true, (72717/500000)⟩, ⟨67, true, (71527/500000)⟩, ⟨279, false, (341937/1000000)⟩, ⟨126, true, (43683/200000)⟩, ⟨178, false, (70881/250000)⟩, ⟨579, true, (13749/100000)⟩, ⟨127, false, (391663/1000000)⟩, ⟨269, false, (335849/1000000)⟩, ⟨679, true, (117173/1000000)⟩, ⟨678, true, (171421/1000000)⟩, ⟨236, true, (8541/62500)⟩, ⟨169, true, (22201/200000)⟩, ⟨467, true, (184153/1000000)⟩, ⟨267, true, (13817/125000)⟩, ⟨247, true, (48979/125000)⟩, ⟨567, true, (108333/1000000)⟩, ⟨245, true, (16241/40000)⟩, ⟨157, true, (31357/250000)⟩, ⟨234, true, (121029/500000)⟩, ⟨257, true, (484/3125)⟩, ⟨149, true, (13167/125000)⟩, ⟨279, true, (110463/500000)⟩, ⟨479, true, (71363/500000)⟩, ⟨268, true, (67901/500000)⟩, ⟨125, false, (6458292413/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 30, 36, 37, 38, 44, 46, 48, 49, 67, 68, 69, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 62, [7, 45, 15], ⟨78, true, (16299/40000)⟩⟩, ⟨.polynomial 65, [17, 10, 41], ⟨123, true, (448071/1000000)⟩⟩, ⟨.polynomial 68, [34, 6, 40], ⟨247, false, (252209/500000)⟩⟩, ⟨.polynomial 119, [23, 30, 31], ⟨249, true, (188871/250000)⟩⟩, ⟨.polynomial 71, [29, 31, 15], ⟨259, true, (32081/62500)⟩⟩, ⟨.polynomial 72, [24, 34, 20], ⟨278, true, (417759/1000000)⟩⟩, ⟨.polynomial 123, [24, 34, 20], ⟨469, true, (111013/250000)⟩⟩, ⟨.polynomial 76, [28, 18, 21], ⟨569, true, (90749/250000)⟩⟩]
def state105 : List Endpoint := [⟨569, true, (90749/250000)⟩, ⟨469, true, (111013/250000)⟩, ⟨278, true, (417759/1000000)⟩, ⟨259, true, (32081/62500)⟩, ⟨249, true, (188871/250000)⟩, ⟨247, false, (252209/500000)⟩, ⟨123, true, (448071/1000000)⟩, ⟨78, true, (16299/40000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 78, [9, 27, 51, 12, 5], ⟨126, true, (8889/40000)⟩⟩, ⟨.polynomial 93, [52, 36, 5, 28, 6], ⟨269, true, (41257/200000)⟩⟩, ⟨.polynomial 94, [32, 36, 11, 49, 41], ⟨145, true, (65741/500000)⟩⟩, ⟨.polynomial 9, [60, 37, 57, 12, 45], ⟨129, true, (109259/1000000)⟩⟩, ⟨.polynomial 95, [10, 48, 0, 15, 24], ⟨139, true, (165683/1000000)⟩⟩, ⟨.polynomial 124, [56, 5, 55, 6, 26], ⟨456, true, (223479/1000000)⟩⟩, ⟨.polynomial 125, [19, 49, 13, 50, 24], ⟨79, true, (207741/1000000)⟩⟩, ⟨.polynomial 122, [35, 17, 34, 53, 27], ⟨467, true, (188227/1000000)⟩⟩]
def state106 : List Endpoint := [⟨467, true, (188227/1000000)⟩, ⟨79, true, (207741/1000000)⟩, ⟨456, true, (223479/1000000)⟩, ⟨139, true, (165683/1000000)⟩, ⟨129, true, (109259/1000000)⟩, ⟨145, true, (65741/500000)⟩, ⟨269, true, (41257/200000)⟩, ⟨126, true, (8889/40000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 97, [36, 52, 43, 54, 28], ⟨479, true, (72749/500000)⟩⟩, ⟨.polynomial 11, [37, 52, 11, 0, 25], ⟨478, true, (284331/1000000)⟩⟩, ⟨.polynomial 120, [22, 53, 12, 54, 28], ⟨279, true, (57143/250000)⟩⟩, ⟨.polynomial 120, [23, 54, 13, 55, 27], ⟨178, true, (7581/40000)⟩⟩, ⟨.polynomial 81, [42, 25, 9, 26, 21, 67, 50], ⟨47, true, (223511/1000000)⟩⟩, ⟨.polynomial 116, [61, 17, 38, 45, 8, 64, 53], ⟨369, true, (25679/200000)⟩⟩, ⟨.polynomial 126, [33, 65, 5, 64, 61, 41, 35], ⟨457, true, (10897/100000)⟩⟩, ⟨.polynomial 28, [73, 46, 24, 70, 72, 0, 57], ⟨257, true, (78091/500000)⟩⟩]
def state107 : List Endpoint := [⟨257, true, (78091/500000)⟩, ⟨457, true, (10897/100000)⟩, ⟨369, true, (25679/200000)⟩, ⟨47, true, (223511/1000000)⟩, ⟨178, true, (7581/40000)⟩, ⟨279, true, (57143/250000)⟩, ⟨478, true, (284331/1000000)⟩, ⟨479, true, (72749/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨257, true, (78091/500000)⟩, ⟨369, true, (25679/200000)⟩, ⟨47, true, (223511/1000000)⟩, ⟨178, true, (7581/40000)⟩, ⟨279, true, (57143/250000)⟩, ⟨478, true, (284331/1000000)⟩, ⟨479, true, (72749/500000)⟩, ⟨467, true, (188227/1000000)⟩, ⟨79, true, (207741/1000000)⟩, ⟨456, true, (223479/1000000)⟩, ⟨269, true, (41257/200000)⟩, ⟨126, true, (8889/40000)⟩, ⟨259, true, (32081/62500)⟩, ⟨48, true, (6743/15625)⟩, ⟨124, true, (779297/1000000)⟩, ⟨167, true, (161911/1000000)⟩, ⟨127, true, (279077/1000000)⟩, ⟨17, true, (112927/500000)⟩, ⟨579, true, (13749/100000)⟩, ⟨236, true, (8541/62500)⟩, ⟨247, true, (48979/125000)⟩, ⟨245, true, (16241/40000)⟩, ⟨249, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 19, 24, 25, 26, 28, 29, 35, 40, 44, 46, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 85, [21, 25, 28, 16, 12, 27, 22], ⟨157, true, (25431/200000)⟩⟩, ⟨.polynomial 35, [3, 18, 28], ⟨14, true, (108473/200000)⟩⟩, ⟨.polynomial 38, [38, 19, 1], ⟨15, true, (446009/1000000)⟩⟩, ⟨.polynomial 39, [39, 11, 21], ⟨59, true, (438231/1000000)⟩⟩, ⟨.polynomial 41, [23, 15, 33], ⟨123, true, (451881/1000000)⟩⟩, ⟨.polynomial 127, [24, 15, 6], ⟨239, true, (58917/125000)⟩⟩, ⟨.polynomial 42, [38, 37, 15], ⟨245, true, (409479/1000000)⟩⟩, ⟨.polynomial 113, [29, 11, 13], ⟨247, false, (20097/40000)⟩⟩]
def state108 : List Endpoint := [⟨247, false, (20097/40000)⟩, ⟨245, true, (409479/1000000)⟩, ⟨239, true, (58917/125000)⟩, ⟨123, true, (451881/1000000)⟩, ⟨59, true, (438231/1000000)⟩, ⟨15, true, (446009/1000000)⟩, ⟨14, true, (108473/200000)⟩, ⟨157, true, (25431/200000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 113, [28, 12, 14], ⟨249, true, (382951/500000)⟩⟩, ⟨.polynomial 44, [9, 13, 27], ⟨259, true, (130561/250000)⟩⟩, ⟨.polynomial 47, [37, 17, 25], ⟨146, true, (221569/500000)⟩⟩, ⟨.polynomial 48, [38, 16, 14], ⟨148, true, (70857/125000)⟩⟩, ⟨.polynomial 50, [17, 18, 36], ⟨489, true, (522829/1000000)⟩⟩, ⟨.polynomial 128, [10], ⟨13, true, (446009/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [37, 13, 31, 50, 53, 7, 28], ⟨247, true, (98537/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 14, 32, 51, 52, 46, 26], ⟨267, true, (111209/1000000)⟩⟩]
def state109 : List Endpoint := [⟨267, true, (111209/1000000)⟩, ⟨247, true, (98537/250000)⟩, ⟨13, true, (446009/1000000)⟩, ⟨489, true, (522829/1000000)⟩, ⟨148, true, (70857/125000)⟩, ⟨146, true, (221569/500000)⟩, ⟨259, true, (130561/250000)⟩, ⟨249, true, (382951/500000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [8, 23, 0, 48, 7, 20], ⟨269, true, (211837/1000000)⟩⟩]
def state110 : List Endpoint := [⟨269, true, (211837/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-446009/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-6743/15625),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-108473/200000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-438231/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-58917/125000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-451881/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-382951/500000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-779297/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-130561/250000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-522829/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-70857/125000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-211837/1000000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-57143/250000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-98537/250000),[])]
def factor16 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-221569/500000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [((590521/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor19 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation34
def factor34 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (446009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((446009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (6743/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((6743/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (108473/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((108473/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (438231/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((438231/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (58917/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((58917/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (451881/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((451881/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (382951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((382951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (779297/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((779297/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (130561/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((130561/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨489, true, (522829/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((522829/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (70857/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((70857/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (211837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((211837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (57143/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((57143/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (98537/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((98537/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (221569/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((221569/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨245, true, (409479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((409479/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation34.terms (by simpa [CoordinateRelation34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((62191/500000),(329657/1000000)), ((62241/500000),(89389/250000)), ((80893/125000),(871867/1000000)), ((80893/125000),(84787/100000)), ((80893/125000),(84787/100000)), ((739841/1000000),(435737/500000)), ((336123/1000000),(548633/1000000)), ((13547/62500),(210591/500000)), ((176429/500000),(260059/500000)), ((9489/15625),(192741/250000)), ((403351/500000),1), ((62191/500000),(143113/500000)), ((62241/500000),(36839/125000)), ((887663/1000000),1)]

def box0 : Box := [((31/251),(33413/100000)), ((31/251),(52473/125000)), ((296159/500000),(220/251)), ((555057/1000000),(220/251)), ((623487/1000000),(220/251)), ((66587/100000),(220/251)), ((78161/250000),(110777/200000)), ((43301/200000),(228873/500000)), ((306501/1000000),(110777/200000)), ((536111/1000000),(156699/200000)), ((745471/1000000),1), ((31/251),(444943/1000000)), ((31/251),(376513/1000000)), ((199647/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(367639/1000000)⟩, ⟨0,2,true,(296159/500000)⟩, ⟨1,3,true,(555057/1000000)⟩, ⟨1,11,false,(444943/1000000)⟩, ⟨2,0,false,(33413/100000)⟩, ⟨2,5,true,(66587/100000)⟩, ⟨3,4,true,(623487/1000000)⟩, ⟨3,12,false,(376513/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(33413/100000)), ((31/251),(360939/1000000)), ((639061/1000000),(220/251)), ((555057/1000000),(220/251)), ((645749/1000000),(220/251)), ((1811/2500),(220/251)), ((78161/250000),(110777/200000)), ((43301/200000),(228873/500000)), ((306501/1000000),(110777/200000)), ((536111/1000000),(156699/200000)), ((745471/1000000),1), ((31/251),(444943/1000000)), ((31/251),(322751/1000000)), ((13638/15625),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(405159/1000000)⟩, ⟨4,2,true,(594841/1000000)⟩, ⟨5,1,false,(360939/1000000)⟩, ⟨5,2,true,(639061/1000000)⟩, ⟨6,12,false,(322751/1000000)⟩, ⟨6,13,true,(13638/15625)⟩, ⟨7,5,true,(1811/2500)⟩, ⟨8,4,true,(645749/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(33413/100000)), ((31/251),(360939/1000000)), ((639061/1000000),(220/251)), ((642667/1000000),(220/251)), ((645749/1000000),(220/251)), ((1811/2500),(220/251)), ((167671/500000),(110777/200000)), ((43301/200000),(228873/500000)), ((352077/1000000),(110777/200000)), ((302303/500000),(156699/200000)), ((31841/40000),1), ((31/251),(4824/15625)), ((31/251),(322751/1000000)), ((13638/15625),1)]
def cutGroup2 : List Cut := [⟨9,10,true,(31841/40000)⟩, ⟨10,3,true,(158771/250000)⟩, ⟨10,11,false,(4824/15625)⟩, ⟨11,3,true,(642667/1000000)⟩, ⟨12,6,true,(167671/500000)⟩, ⟨13,8,true,(352077/1000000)⟩, ⟨14,9,true,(581687/1000000)⟩, ⟨15,9,true,(302303/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(33413/100000)), ((31/251),(360939/1000000)), ((645749/1000000),(220/251)), ((322171/500000),(220/251)), ((645749/1000000),(850189/1000000)), ((1811/2500),(436011/500000)), ((167671/500000),(110777/200000)), ((43301/200000),(433357/1000000)), ((352077/1000000),(110777/200000)), ((302303/500000),(156699/200000)), ((80177/100000),1), ((31/251),(307927/1000000)), ((31/251),(295589/1000000)), ((13638/15625),1)]
def cutGroup3 : List Cut := [⟨16,7,false,(433357/1000000)⟩, ⟨17,2,true,(645749/1000000)⟩, ⟨18,4,false,(850189/1000000)⟩, ⟨6,12,false,(295589/1000000)⟩, ⟨9,10,true,(80177/100000)⟩, ⟨10,11,false,(307927/1000000)⟩, ⟨11,3,true,(322171/500000)⟩, ⟨19,5,false,(436011/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(33413/100000)), ((31/251),(360939/1000000)), ((645749/1000000),(175151/200000)), ((322171/500000),(436011/500000)), ((645749/1000000),(850189/1000000)), ((1811/2500),(436011/500000)), ((167671/500000),(552231/1000000)), ((43301/200000),(215677/500000)), ((352077/1000000),(266071/500000)), ((302303/500000),(781499/1000000)), ((80177/100000),1), ((31/251),(307927/1000000)), ((31/251),(295589/1000000)), ((873823/1000000),1)]
def cutGroup4 : List Cut := [⟨19,13,true,(873823/1000000)⟩, ⟨20,6,false,(552231/1000000)⟩, ⟨20,7,false,(432287/1000000)⟩, ⟨21,9,false,(781499/1000000)⟩, ⟨14,8,false,(266071/500000)⟩, ⟨16,7,false,(215677/500000)⟩, ⟨22,3,false,(436011/500000)⟩, ⟨23,2,false,(175151/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((99/800),(329657/1000000)), ((62143/500000),(360939/1000000)), ((645749/1000000),(175151/200000)), ((322171/500000),(850189/1000000)), ((645749/1000000),(850189/1000000)), ((1811/2500),(436011/500000)), ((167671/500000),(552231/1000000)), ((43301/200000),(215677/500000)), ((352077/1000000),(266071/500000)), ((302303/500000),(781499/1000000)), ((80177/100000),1), ((123757/1000000),(307927/1000000)), ((62143/500000),(295589/1000000)), ((873823/1000000),1)]
def cutGroup5 : List Cut := [⟨24,12,true,(24849/200000)⟩, ⟨25,1,true,(24849/200000)⟩, ⟨26,3,false,(850189/1000000)⟩, ⟨27,0,true,(99/800)⟩, ⟨28,1,true,(62143/500000)⟩, ⟨2,0,false,(329657/1000000)⟩, ⟨29,12,true,(62143/500000)⟩, ⟨30,11,true,(123757/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((99/800),(329657/1000000)), ((62143/500000),(89389/250000)), ((645749/1000000),(435989/500000)), ((322171/500000),(850189/1000000)), ((64653/100000),(84787/100000)), ((739841/1000000),(436011/500000)), ((167671/500000),(552231/1000000)), ((43301/200000),(215677/500000)), ((352077/1000000),(266071/500000)), ((302303/500000),(781499/1000000)), ((403351/500000),1), ((123757/1000000),(307927/1000000)), ((62143/500000),(36839/125000)), ((437301/500000),1)]
def cutGroup6 : List Cut := [⟨5,1,false,(89389/250000)⟩, ⟨18,4,false,(84787/100000)⟩, ⟨6,12,false,(36839/125000)⟩, ⟨6,13,true,(437301/500000)⟩, ⟨7,5,true,(739841/1000000)⟩, ⟨8,4,true,(64653/100000)⟩, ⟨9,2,false,(435989/500000)⟩, ⟨9,10,true,(403351/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((99/800),(329657/1000000)), ((62143/500000),(89389/250000)), ((645749/1000000),(435989/500000)), ((80893/125000),(850189/1000000)), ((64653/100000),(84787/100000)), ((739841/1000000),(435737/500000)), ((336123/1000000),(548633/1000000)), ((43301/200000),(53709/125000)), ((176429/500000),(266071/500000)), ((302303/500000),(781499/1000000)), ((403351/500000),1), ((123757/1000000),(143113/500000)), ((62143/500000),(36839/125000)), ((887663/1000000),1)]
def cutGroup7 : List Cut := [⟨10,11,false,(143113/500000)⟩, ⟨11,3,true,(80893/125000)⟩, ⟨19,5,false,(435737/500000)⟩, ⟨19,13,true,(887663/1000000)⟩, ⟨20,6,false,(548633/1000000)⟩, ⟨20,7,false,(53709/125000)⟩, ⟨12,6,true,(336123/1000000)⟩, ⟨13,8,true,(176429/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62191/500000),(329657/1000000)), ((62143/500000),(89389/250000)), ((64653/100000),(435989/500000)), ((80893/125000),(850189/1000000)), ((64653/100000),(84787/100000)), ((739841/1000000),(435737/500000)), ((336123/1000000),(548633/1000000)), ((13547/62500),(210591/500000)), ((176429/500000),(260059/500000)), ((9489/15625),(192741/250000)), ((403351/500000),1), ((62191/500000),(143113/500000)), ((62143/500000),(36839/125000)), ((887663/1000000),1)]
def cutGroup8 : List Cut := [⟨21,9,false,(192741/250000)⟩, ⟨14,8,false,(260059/500000)⟩, ⟨31,7,true,(13547/62500)⟩, ⟨15,9,true,(9489/15625)⟩, ⟨16,7,false,(210591/500000)⟩, ⟨17,2,true,(64653/100000)⟩, ⟨32,0,true,(62191/500000)⟩, ⟨33,11,true,(62191/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨23,2,false,(871867/1000000)⟩, ⟨24,12,true,(62241/500000)⟩, ⟨25,1,true,(62241/500000)⟩, ⟨26,3,false,(84787/100000)⟩, ⟨26,4,true,(80893/125000)⟩, ⟨34,2,true,(80893/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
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
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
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
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  exact coordinate_bounds p hbox hs hstate110


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-147997261361/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-4053545433/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-80292567469/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-29912114047/125000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-16709603141/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-24531335501/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((611136391/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-53262035931/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-13234752657/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-56558774551/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-267802366799/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-267930626529/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-3507049999/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-81334816479/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-31803095553/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((80598264929/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((5503731611/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨459, false, (136170811969/500000000000)⟩, ⟨457, false, (3030106793/12500000000)⟩, ⟨349, false, (39800271497/50000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨128, false, (12478455601/15625000000)⟩, ⟨126, false, (211033073149/500000000000)⟩, ⟨125, false, (196212975709/250000000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨245, false, (33580026417/62500000000)⟩, ⟨237, false, (28810346457/50000000000)⟩, ⟨123, false, (65132659549/100000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨234, false, (12673706399/20000000000)⟩, ⟨79, false, (49413822797/125000000000)⟩, ⟨18, false, (186773/250000)⟩, ⟨59, false, (79176444223/125000000000)⟩, ⟨15, false, (15835922351/25000000000)⟩, ⟨14, false, (186773/250000)⟩, ⟨13, false, (162841215191/250000000000)⟩, ⟨35, false, (434441102573/500000000000)⟩, ⟨34, false, (781469813671/1000000000000)⟩, ⟨24, false, (128736791857/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (81334816479/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (120605478241/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (293663683453/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (41373878243/250000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (2671570143/20000000000)⟩, ⟨145, true, (4493787093/31250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80893/125000)⟩, ⟨349, true, (487241318499/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (3706151889/12500000000)⟩, ⟨134, true, (659021544701/1000000000000)⟩, ⟨345, true, (17957814321/125000000000)⟩, ⟨289, true, (203253474103/500000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (55249032783/500000000000)⟩, ⟨127, true, (53262035931/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (255584388371/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (176674157867/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (5856410521/31250000000)⟩, ⟨89, true, (227775466977/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (9046044117/62500000000)⟩, ⟨16, true, (17234034579/125000000000)⟩, ⟨58, true, (11377462997/20000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (51273/125000)⟩, ⟨45, true, (23096574369/100000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (147997261361/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (80893/125000)⟩, ⟨27, true, (6500205269/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (165708297881/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((165708297881/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (91006325749/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((91006325749/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (136170811969/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((136170811969/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (3030106793/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((3030106793/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (39800271497/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((39800271497/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (26756212907/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((26756212907/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (12478455601/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((12478455601/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (211033073149/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((211033073149/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (196212975709/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((196212975709/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437759/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437759/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108566965859/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108566965859/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (33580026417/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((33580026417/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (28810346457/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((28810346457/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (65132659549/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((65132659549/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (149477/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((149477/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (12673706399/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((12673706399/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,9) true (49413822797/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((49413822797/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (186773/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((186773/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (79176444223/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((79176444223/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (15835922351/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((15835922351/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (186773/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((186773/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (162841215191/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((162841215191/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (434441102573/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((434441102573/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (781469813671/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((781469813671/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (128736791857/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((128736791857/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (81334816479/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-81334816479/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (120605478241/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-120605478241/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (293663683453/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-293663683453/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,7,8) true (41373878243/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-41373878243/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (2671570143/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-2671570143/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (4493787093/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-4493787093/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (80893/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-80893/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (487241318499/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-487241318499/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (3706151889/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-3706151889/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (659021544701/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-659021544701/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (17957814321/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-17957814321/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (203253474103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-203253474103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (55249032783/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-55249032783/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (53262035931/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-53262035931/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (255584388371/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-255584388371/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (176674157867/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-176674157867/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (5856410521/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-5856410521/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (227775466977/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-227775466977/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (9046044117/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-9046044117/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (17234034579/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-17234034579/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (11377462997/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-11377462997/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (51273/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-51273/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (23096574369/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-23096574369/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (147997261361/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-147997261361/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (80893/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-80893/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (6500205269/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-6500205269/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 1 2 4 5 6
def clause : Clause := [[(1,[245, 16]), (-1,[456, 12]), (-1,[256, 14]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (1,[17, 489]), (-1,[47, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,4,1)
def clause : Clause := [[(1,[234]), (1,[124]), (-1,[123]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(-1,[134]), (-1,[136]), (1,[346]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (4,6,0,7,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (1,[124, 457]), (-1,[247, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 7 4 5 6 9
def clause : Clause := [[(-1,[456, 179]), (-1,[569, 147]), (1,[469, 157]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 1 4 7 8 9
def clause : Clause := [[(-1,[478, 19]), (-1,[789, 14]), (1,[489, 17]), (-1,[479, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 6 2 3 1 8
def clause : Clause := [[(-1,[123, 68]), (-1,[138, 26]), (1,[128, 36]), (-1,[238, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(-1,[234, 789]), (-1,[348, 279]), (1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (1,[127, 169]), (-1,[129, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (-1,[267, 469]), (1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(1,[346, 168]), (-1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,3,1,7,9⟩
def clause : Clause := [[(-1,[136, 679]), (-1,[367, 169]), (1,[369, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (-1,[378, 179]), (1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,4,6,8,9⟩
def clause : Clause := [[(-1,[467, 789]), (1,[478, 679]), (-1,[479, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,1,6,8,9⟩
def clause : Clause := [[(-1,[167, 789]), (1,[178, 679]), (-1,[179, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨8,3,1,6,7⟩
def clause : Clause := [[(1,[138, 678]), (-1,[368, 178]), (-1,[378, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨9,2,1,6,7⟩
def clause : Clause := [[(-1,[129, 679]), (-1,[269, 179]), (1,[279, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(1,[139, 679]), (-1,[369, 179]), (-1,[379, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨9,4,6,7,8⟩
def clause : Clause := [[(-1,[469, 789]), (-1,[479, 689]), (1,[489, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (-1,[179, 689]), (1,[189, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 2 5 3 4 6 7
def clause : Clause := [[(-1,[346, 257]), (1,[467, 235]), (-1,[367, 245]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 2 5 3 4 7 8
def clause : Clause := [[(1,[347, 258]), (-1,[478, 235]), (-1,[378, 245]), (-1,[348, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 1 4 6 7 9
def clause : Clause := [[(-1,[467, 129]), (-1,[679, 124]), (-1,[479, 126]), (1,[469, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 1 4 7 8 9
def clause : Clause := [[(-1,[478, 129]), (-1,[789, 124]), (1,[489, 127]), (-1,[479, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 6 1 7 8 9
def clause : Clause := [[(1,[178, 269]), (-1,[789, 126]), (-1,[189, 267]), (-1,[179, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 2 9 1 6 7 8
def clause : Clause := [[(1,[167, 289]), (-1,[678, 129]), (-1,[178, 269]), (-1,[168, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 6 2 1 7 8
def clause : Clause := [[(-1,[127, 368]), (-1,[178, 236]), (-1,[278, 136]), (1,[128, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 3 6 2 1 7 9
def clause : Clause := [[(1,[127, 369]), (-1,[179, 236]), (-1,[279, 136]), (-1,[129, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 4 7 3 1 6 8
def clause : Clause := [[(-1,[136, 478]), (1,[168, 347]), (-1,[368, 147]), (-1,[138, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (1,[467, 128]), (-1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 7 9 2 3 4 6
def clause : Clause := [[(-1,[234, 679]), (1,[346, 279]), (-1,[246, 379]), (-1,[236, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 7 9 2 1 6 8
def clause : Clause := [[(-1,[126, 789]), (-1,[168, 279]), (-1,[268, 179]), (1,[128, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 7 9 3 4 1 6
def clause : Clause := [[(1,[134, 679]), (-1,[146, 379]), (-1,[136, 479]), (-1,[346, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 7 9 3 4 6 8
def clause : Clause := [[(-1,[346, 789]), (1,[468, 379]), (-1,[368, 479]), (-1,[348, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 7 9 4 1 6 8
def clause : Clause := [[(-1,[146, 789]), (-1,[168, 479]), (-1,[468, 179]), (1,[148, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.affine (2,4,1,8)
def clause : Clause := [[(1,[124]), (-1,[128]), (1,[248]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (1,[268]), (-1,[248]), (1,[468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,7,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 73, 46], ⟨13, true, (10121/31250)⟩⟩, ⟨.polynomial 1, [76, 73, 34], ⟨15, true, (20671/62500)⟩⟩, ⟨.polynomial 2, [65, 61, 43], ⟨245, true, (159789/500000)⟩⟩, ⟨.polynomial 2, [14, 66, 62], ⟨456, false, (351281/1000000)⟩⟩, ⟨.polynomial 3, [63, 59, 34], ⟨258, true, (348669/1000000)⟩⟩, ⟨.polynomial 4, [41, 40, 30], ⟨489, true, (70299/200000)⟩⟩, ⟨.polynomial 5, [93, 66, 92, 3, 16], ⟨25, true, (99211/500000)⟩⟩, ⟨.polynomial 6, [71, 66, 70, 67, 18], ⟨126, true, (42161/200000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (42161/200000)⟩, ⟨25, true, (99211/500000)⟩, ⟨489, true, (70299/200000)⟩, ⟨258, true, (348669/1000000)⟩, ⟨456, false, (351281/1000000)⟩, ⟨245, true, (159789/500000)⟩, ⟨15, true, (20671/62500)⟩, ⟨13, true, (10121/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [91, 57, 88, 60, 31], ⟨358, true, (94111/1000000)⟩⟩, ⟨.polynomial 8, [76, 58, 75, 60, 24], ⟨138, true, (2151/15625)⟩⟩, ⟨.polynomial 9, [76, 58, 75, 59, 25], ⟨389, true, (112453/1000000)⟩⟩, ⟨.polynomial 10, [73, 48, 72, 49, 21], ⟨479, true, (20837/200000)⟩⟩, ⟨.polynomial 11, [11, 43, 83, 59, 31], ⟨139, true, (71281/500000)⟩⟩, ⟨.polynomial 12, [77, 59, 5, 64, 26], ⟨146, true, (314201/1000000)⟩⟩, ⟨.polynomial 13, [78, 45, 71, 56, 22], ⟨149, true, (6499/62500)⟩⟩, ⟨.polynomial 14, [78, 49, 74, 1, 22], ⟨456, true, (133939/1000000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (133939/1000000)⟩, ⟨149, true, (6499/62500)⟩, ⟨146, true, (314201/1000000)⟩, ⟨139, true, (71281/500000)⟩, ⟨479, true, (20837/200000)⟩, ⟨389, true, (112453/1000000)⟩, ⟨138, true, (2151/15625)⟩, ⟨358, true, (94111/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [87, 41, 85, 43, 32], ⟨189, true, (129051/1000000)⟩⟩, ⟨.polynomial 16, [44, 100, 60, 15, 4, 92, 35], ⟨137, true, (164507/1000000)⟩⟩, ⟨.polynomial 17, [43, 97, 12, 93, 6, 92, 36], ⟨478, true, (11193/62500)⟩⟩, ⟨.polynomial 18, [44, 17, 2, 94, 46, 93, 37], ⟨178, true, (151031/1000000)⟩⟩, ⟨.polynomial 19, [4, 106, 79, 98, 83, 18, 31], ⟨16, true, (18929/125000)⟩⟩, ⟨.polynomial 20, [18, 93, 63, 105, 85, 96, 29], ⟨47, true, (2527/15625)⟩⟩, ⟨.polynomial 21, [69, 92, 56, 102, 68, 96, 39], ⟨356, true, (187929/1000000)⟩⟩, ⟨.polynomial 22, [69, 84, 51, 91, 10, 86, 33], ⟨369, true, (109643/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (109643/1000000)⟩, ⟨356, true, (187929/1000000)⟩, ⟨47, true, (2527/15625)⟩, ⟨16, true, (18929/125000)⟩, ⟨178, true, (151031/1000000)⟩, ⟨478, true, (11193/62500)⟩, ⟨137, true, (164507/1000000)⟩, ⟨189, true, (129051/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [70, 19, 68, 84, 14, 83, 38], ⟨168, true, (62061/500000)⟩⟩, ⟨.polynomial 24, [18, 71, 84, 24, 110, 72, 38], ⟨56, true, (83489/500000)⟩⟩, ⟨.polynomial 25, [103, 16, 96, 77, 102, 72, 47], ⟨468, true, (153583/1000000)⟩⟩, ⟨.polynomial 26, [1, 17, 97, 74, 101, 73, 48], ⟨568, true, (208909/1000000)⟩⟩, ⟨.polynomial 27, [25, 74, 87, 79, 91, 75, 41], ⟨456, true, (58033/250000)⟩⟩, ⟨.polynomial 27, [26, 75, 88, 80, 92, 76, 25], ⟨123, true, (430407/1000000)⟩⟩, ⟨.polynomial 28, [93, 12, 86, 81, 92, 76, 43], ⟨467, true, (6297/40000)⟩⟩, ⟨.polynomial 29, [114, 69, 106, 82, 112, 73, 51], ⟨357, true, (13723/62500)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (13723/62500)⟩, ⟨467, true, (6297/40000)⟩, ⟨123, true, (430407/1000000)⟩, ⟨456, true, (58033/250000)⟩, ⟨568, true, (208909/1000000)⟩, ⟨468, true, (153583/1000000)⟩, ⟨56, true, (83489/500000)⟩, ⟨168, true, (62061/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [86, 17, 57, 96, 85, 70, 33], ⟨279, true, (182047/1000000)⟩⟩, ⟨.polynomial 31, [120, 66, 97, 108, 119, 73, 53], ⟨257, true, (134279/1000000)⟩⟩, ⟨.polynomial 32, [98, 60, 19, 90, 91, 3, 43], ⟨167, true, (105981/1000000)⟩⟩, ⟨.polynomial 33, [86, 60, 25, 23, 84, 62, 36], ⟨379, true, (115761/1000000)⟩⟩, ⟨.polynomial 34, [114, 61, 74, 105, 14, 19, 36], ⟨17, true, (38239/250000)⟩⟩, ⟨.polynomial 35, [88, 62, 75, 26, 87, 20, 37], ⟨137, true, (10373/62500)⟩⟩, ⟨.polynomial 36, [115, 108, 11], ⟨48, true, (339583/1000000)⟩⟩, ⟨.polynomial 37, [114, 2, 72], ⟨15, true, (84739/250000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (84739/250000)⟩, ⟨48, true, (339583/1000000)⟩, ⟨137, true, (10373/62500)⟩, ⟨17, true, (38239/250000)⟩, ⟨379, true, (115761/1000000)⟩, ⟨167, true, (105981/1000000)⟩, ⟨257, true, (134279/1000000)⟩, ⟨279, true, (182047/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨15, true, (84739/250000)⟩, ⟨48, true, (339583/1000000)⟩, ⟨137, true, (10373/62500)⟩, ⟨17, true, (38239/250000)⟩, ⟨379, true, (115761/1000000)⟩, ⟨167, true, (105981/1000000)⟩, ⟨257, true, (134279/1000000)⟩, ⟨279, true, (182047/1000000)⟩, ⟨357, true, (13723/62500)⟩, ⟨467, true, (6297/40000)⟩, ⟨123, true, (430407/1000000)⟩, ⟨456, true, (58033/250000)⟩, ⟨568, true, (208909/1000000)⟩, ⟨168, true, (62061/500000)⟩, ⟨369, true, (109643/1000000)⟩, ⟨356, true, (187929/1000000)⟩, ⟨47, true, (2527/15625)⟩, ⟨16, true, (18929/125000)⟩, ⟨178, true, (151031/1000000)⟩, ⟨478, true, (11193/62500)⟩, ⟨189, true, (129051/1000000)⟩, ⟨149, true, (6499/62500)⟩, ⟨139, true, (71281/500000)⟩, ⟨389, true, (112453/1000000)⟩, ⟨138, true, (2151/15625)⟩, ⟨358, true, (94111/1000000)⟩, ⟨126, true, (42161/200000)⟩, ⟨456, false, (351281/1000000)⟩, ⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨459, false, (136170811969/500000000000)⟩, ⟨457, false, (3030106793/12500000000)⟩, ⟨349, false, (39800271497/50000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨128, false, (12478455601/15625000000)⟩, ⟨125, false, (196212975709/250000000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨245, false, (33580026417/62500000000)⟩, ⟨237, false, (28810346457/50000000000)⟩, ⟨123, false, (65132659549/100000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨234, false, (12673706399/20000000000)⟩, ⟨18, false, (186773/250000)⟩, ⟨15, false, (15835922351/25000000000)⟩, ⟨14, false, (186773/250000)⟩, ⟨13, false, (162841215191/250000000000)⟩, ⟨35, false, (434441102573/500000000000)⟩, ⟨34, false, (781469813671/1000000000000)⟩, ⟨24, false, (128736791857/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (120605478241/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (4493787093/31250000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80893/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (659021544701/1000000000000)⟩, ⟨345, true, (17957814321/125000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (55249032783/500000000000)⟩, ⟨127, true, (53262035931/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (255584388371/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (176674157867/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (227775466977/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (11377462997/20000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (51273/125000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (147997261361/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (80893/125000)⟩, ⟨27, true, (6500205269/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 29, 30, 31, 32, 36, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 67, 69, 71, 72, 73, 78, 79, 80, 82, 85, 86, 87, 89, 91, 92, 94, 95, 97, 98, 99, 100, 101, 103, 104, 106, 109, 110, 111, 114, 115, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [17, 77, 13], ⟨18, true, (184277/500000)⟩⟩, ⟨.polynomial 39, [11, 38, 65], ⟨234, true, (55223/250000)⟩⟩, ⟨.polynomial 40, [75, 72, 13], ⟨245, true, (104533/250000)⟩⟩, ⟨.polynomial 41, [40, 76, 29], ⟨146, false, (564731/1000000)⟩⟩, ⟨.polynomial 42, [74, 71, 16], ⟨258, true, (394909/1000000)⟩⟩, ⟨.polynomial 43, [11, 12, 57], ⟨259, true, (204663/500000)⟩⟩, ⟨.polynomial 44, [70, 67, 2], ⟨346, true, (18729/100000)⟩⟩, ⟨.polynomial 45, [15, 11, 59], ⟨359, true, (428329/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (428329/1000000)⟩, ⟨346, true, (18729/100000)⟩, ⟨259, true, (204663/500000)⟩, ⟨258, true, (394909/1000000)⟩, ⟨146, false, (564731/1000000)⟩, ⟨245, true, (104533/250000)⟩, ⟨234, true, (55223/250000)⟩, ⟨18, true, (184277/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [64, 17, 13], ⟨146, true, (178203/500000)⟩⟩, ⟨.polynomial 47, [65, 28, 27], ⟨148, true, (423119/1000000)⟩⟩, ⟨.polynomial 48, [11, 59], ⟨248, true, (168647/1000000)⟩⟩, ⟨.polynomial 49, [22, 42], ⟨467, true, (88563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [60, 5, 93, 97, 92, 20, 70], ⟨567, true, (54031/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [59, 74, 30, 98, 89, 36, 33], ⟨689, true, (163809/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [59, 70, 17, 30, 97, 77, 38], ⟨378, true, (25667/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [59, 70, 18, 95, 105, 12, 89], ⟨247, true, (375389/1000000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (375389/1000000)⟩, ⟨378, true, (25667/250000)⟩, ⟨689, true, (163809/1000000)⟩, ⟨567, true, (54031/500000)⟩, ⟨467, true, (88563/500000)⟩, ⟨248, true, (168647/1000000)⟩, ⟨148, true, (423119/1000000)⟩, ⟨146, true, (178203/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [60, 71, 19, 96, 104, 86, 42], ⟨267, true, (22059/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 30, 94, 34, 108, 27, 92], ⟨236, true, (135001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [59, 33, 88, 0, 105, 102, 98], ⟨67, true, (60513/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [59, 80, 45, 1, 14, 44, 73], ⟨568, true, (108773/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 81, 46, 2, 86, 5, 38], ⟨678, true, (137869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 82, 47, 3, 28, 25, 72], ⟨679, true, (113081/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [61, 82, 5, 4, 90, 44, 73], ⟨169, true, (105311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [61, 34, 93, 96, 112, 105, 23], ⟨16, true, (47619/250000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (47619/250000)⟩, ⟨169, true, (105311/1000000)⟩, ⟨679, true, (113081/1000000)⟩, ⟨678, true, (137869/1000000)⟩, ⟨568, true, (108773/500000)⟩, ⟨67, true, (60513/500000)⟩, ⟨236, true, (135001/1000000)⟩, ⟨267, true, (22059/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [62, 35, 94, 97, 13, 19], ⟨268, true, (24387/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [63, 36, 95, 98, 97, 19], ⟨269, true, (190979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [64, 37, 96, 99, 63, 85], ⟨146, false, (542969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [65, 38, 97, 100, 63, 84], ⟨469, false, (556327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 19, 54, 101, 103, 91, 52], ⟨368, true, (48891/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [66, 85, 98, 13, 66], ⟨127, false, (400147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [67, 86, 99, 14, 66, 98], ⟨279, false, (177803/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [68, 87, 100, 15, 29, 95], ⟨347, true, (308487/1000000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (308487/1000000)⟩, ⟨279, false, (177803/500000)⟩, ⟨127, false, (400147/1000000)⟩, ⟨368, true, (48891/500000)⟩, ⟨469, false, (556327/1000000)⟩, ⟨146, false, (542969/1000000)⟩, ⟨269, true, (190979/1000000)⟩, ⟨268, true, (24387/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, true, (308487/1000000)⟩, ⟨279, false, (177803/500000)⟩, ⟨127, false, (400147/1000000)⟩, ⟨368, true, (48891/500000)⟩, ⟨469, false, (556327/1000000)⟩, ⟨146, false, (542969/1000000)⟩, ⟨269, true, (190979/1000000)⟩, ⟨268, true, (24387/250000)⟩, ⟨16, true, (47619/250000)⟩, ⟨169, true, (105311/1000000)⟩, ⟨679, true, (113081/1000000)⟩, ⟨678, true, (137869/1000000)⟩, ⟨568, true, (108773/500000)⟩, ⟨67, true, (60513/500000)⟩, ⟨236, true, (135001/1000000)⟩, ⟨267, true, (22059/200000)⟩, ⟨247, true, (375389/1000000)⟩, ⟨689, true, (163809/1000000)⟩, ⟨567, true, (54031/500000)⟩, ⟨467, true, (88563/500000)⟩, ⟨248, true, (168647/1000000)⟩, ⟨148, true, (423119/1000000)⟩, ⟨146, true, (178203/500000)⟩, ⟨359, true, (428329/1000000)⟩, ⟨346, true, (18729/100000)⟩, ⟨245, true, (104533/250000)⟩, ⟨234, true, (55223/250000)⟩, ⟨18, true, (184277/500000)⟩, ⟨137, true, (10373/62500)⟩, ⟨379, true, (115761/1000000)⟩, ⟨257, true, (134279/1000000)⟩, ⟨279, true, (182047/1000000)⟩, ⟨168, true, (62061/500000)⟩, ⟨369, true, (109643/1000000)⟩, ⟨178, true, (151031/1000000)⟩, ⟨149, true, (6499/62500)⟩, ⟨139, true, (71281/500000)⟩, ⟨138, true, (2151/15625)⟩, ⟨126, true, (42161/200000)⟩, ⟨456, false, (351281/1000000)⟩, ⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨459, false, (136170811969/500000000000)⟩, ⟨349, false, (39800271497/50000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨128, false, (12478455601/15625000000)⟩, ⟨125, false, (196212975709/250000000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨245, false, (33580026417/62500000000)⟩, ⟨237, false, (28810346457/50000000000)⟩, ⟨123, false, (65132659549/100000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨234, false, (12673706399/20000000000)⟩, ⟨18, false, (186773/250000)⟩, ⟨15, false, (15835922351/25000000000)⟩, ⟨14, false, (186773/250000)⟩, ⟨35, false, (434441102573/500000000000)⟩, ⟨34, false, (781469813671/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (4493787093/31250000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80893/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (659021544701/1000000000000)⟩, ⟨345, true, (17957814321/125000000000)⟩, ⟨129, true, (55249032783/500000000000)⟩, ⟨127, true, (53262035931/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (255584388371/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (11377462997/20000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (51273/125000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (80893/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 34, 36, 38, 39, 45, 46, 50, 53, 54, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 85, 88, 89, 91, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [48, 62, 71, 16, 20, 21], ⟨478, true, (100467/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [49, 63, 72, 17, 75, 36], ⟨479, true, (59627/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 64, 30, 2, 25, 65, 63], ⟨579, true, (129423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 1, 32, 3, 68, 25, 12], ⟨167, true, (136077/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [9, 0, 23, 66, 92, 91, 90], ⟨27, true, (69807/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [45, 64, 3, 4, 87, 32, 83], ⟨17, true, (187079/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [46, 65, 4, 5, 74, 43, 42], ⟨137, true, (106149/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [47, 66, 5, 6, 31, 10, 40], ⟨367, true, (7121/62500)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (7121/62500)⟩, ⟨137, true, (106149/500000)⟩, ⟨17, true, (187079/1000000)⟩, ⟨27, true, (69807/500000)⟩, ⟨167, true, (136077/1000000)⟩, ⟨579, true, (129423/1000000)⟩, ⟨479, true, (59627/500000)⟩, ⟨478, true, (100467/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [48, 67, 6, 7, 30, 40, 17], ⟨167, true, (5757/40000)⟩⟩, ⟨.polynomial 50, [24, 0], ⟨124, true, (76107/100000)⟩⟩, ⟨.polynomial 51, [25, 20], ⟨249, true, (365113/500000)⟩⟩, ⟨.polynomial 52, [95, 24, 3], ⟨37, true, (163981/500000)⟩⟩, ⟨.polynomial 53, [25, 89, 23], ⟨78, true, (70379/200000)⟩⟩, ⟨.polynomial 54, [27, 51, 78], ⟨123, true, (219403/500000)⟩⟩, ⟨.polynomial 55, [28, 20, 47], ⟨239, true, (435623/1000000)⟩⟩, ⟨.polynomial 56, [90, 30, 34], ⟨247, true, (380421/1000000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (380421/1000000)⟩, ⟨239, true, (435623/1000000)⟩, ⟨123, true, (219403/500000)⟩, ⟨78, true, (70379/200000)⟩, ⟨37, true, (163981/500000)⟩, ⟨249, true, (365113/500000)⟩, ⟨124, true, (76107/100000)⟩, ⟨167, true, (5757/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 3, [88, 23, 28], ⟨258, true, (204047/500000)⟩⟩, ⟨.polynomial 57, [47, 48, 14], ⟨259, true, (445749/1000000)⟩⟩, ⟨.polynomial 58, [33, 25, 29], ⟨278, true, (21607/62500)⟩⟩, ⟨.polynomial 59, [26, 25, 36], ⟨289, true, (28271/62500)⟩⟩, ⟨.polynomial 60, [20, 49, 18], ⟨349, true, (271751/500000)⟩⟩, ⟨.polynomial 61, [83, 20, 55], ⟨148, true, (88993/200000)⟩⟩, ⟨.polynomial 4, [21, 20, 81], ⟨489, true, (103297/250000)⟩⟩, ⟨.polynomial 62, [41, 20, 33], ⟨569, true, (175283/500000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (175283/500000)⟩, ⟨489, true, (103297/250000)⟩, ⟨148, true, (88993/200000)⟩, ⟨349, true, (271751/500000)⟩, ⟨289, true, (28271/62500)⟩, ⟨278, true, (21607/62500)⟩, ⟨259, true, (445749/1000000)⟩, ⟨258, true, (204047/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [14, 96, 99, 97, 73], ⟨126, true, (27527/125000)⟩⟩, ⟨.polynomial 63, [100, 7, 14, 97, 74], ⟨269, true, (101777/500000)⟩⟩, ⟨.polynomial 8, [12, 93, 102, 94, 79], ⟨138, true, (161117/1000000)⟩⟩, ⟨.polynomial 9, [103, 6, 12, 94, 80], ⟨389, true, (8981/62500)⟩⟩, ⟨.polynomial 64, [97, 1, 95, 94, 72], ⟨358, true, (48663/500000)⟩⟩, ⟨.polynomial 65, [55, 6, 18, 96, 72], ⟨248, true, (99987/500000)⟩⟩, ⟨.polynomial 66, [55, 92, 14, 94, 78], ⟨457, true, (107757/1000000)⟩⟩, ⟨.polynomial 67, [17, 91, 101, 24, 33], ⟨139, true, (160609/1000000)⟩⟩]
def state12 : List Endpoint := [⟨139, true, (160609/1000000)⟩, ⟨457, true, (107757/1000000)⟩, ⟨248, true, (99987/500000)⟩, ⟨358, true, (48663/500000)⟩, ⟨389, true, (8981/62500)⟩, ⟨138, true, (161117/1000000)⟩, ⟨269, true, (101777/500000)⟩, ⟨126, true, (27527/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨139, true, (160609/1000000)⟩, ⟨457, true, (107757/1000000)⟩, ⟨248, true, (99987/500000)⟩, ⟨358, true, (48663/500000)⟩, ⟨389, true, (8981/62500)⟩, ⟨138, true, (161117/1000000)⟩, ⟨269, true, (101777/500000)⟩, ⟨126, true, (27527/125000)⟩, ⟨569, true, (175283/500000)⟩, ⟨148, true, (88993/200000)⟩, ⟨289, true, (28271/62500)⟩, ⟨278, true, (21607/62500)⟩, ⟨258, true, (204047/500000)⟩, ⟨247, true, (380421/1000000)⟩, ⟨78, true, (70379/200000)⟩, ⟨37, true, (163981/500000)⟩, ⟨249, true, (365113/500000)⟩, ⟨124, true, (76107/100000)⟩, ⟨167, true, (5757/40000)⟩, ⟨367, true, (7121/62500)⟩, ⟨137, true, (106149/500000)⟩, ⟨17, true, (187079/1000000)⟩, ⟨27, true, (69807/500000)⟩, ⟨579, true, (129423/1000000)⟩, ⟨279, false, (177803/500000)⟩, ⟨127, false, (400147/1000000)⟩, ⟨368, true, (48891/500000)⟩, ⟨469, false, (556327/1000000)⟩, ⟨146, false, (542969/1000000)⟩, ⟨16, true, (47619/250000)⟩, ⟨169, true, (105311/1000000)⟩, ⟨679, true, (113081/1000000)⟩, ⟨678, true, (137869/1000000)⟩, ⟨568, true, (108773/500000)⟩, ⟨236, true, (135001/1000000)⟩, ⟨267, true, (22059/200000)⟩, ⟨689, true, (163809/1000000)⟩, ⟨245, true, (104533/250000)⟩, ⟨234, true, (55223/250000)⟩, ⟨279, true, (182047/1000000)⟩, ⟨456, false, (351281/1000000)⟩, ⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨459, false, (136170811969/500000000000)⟩, ⟨349, false, (39800271497/50000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨128, false, (12478455601/15625000000)⟩, ⟨125, false, (196212975709/250000000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨245, false, (33580026417/62500000000)⟩, ⟨237, false, (28810346457/50000000000)⟩, ⟨123, false, (65132659549/100000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨234, false, (12673706399/20000000000)⟩, ⟨18, false, (186773/250000)⟩, ⟨15, false, (15835922351/25000000000)⟩, ⟨14, false, (186773/250000)⟩, ⟨35, false, (434441102573/500000000000)⟩, ⟨34, false, (781469813671/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (4493787093/31250000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80893/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (659021544701/1000000000000)⟩, ⟨129, true, (55249032783/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (255584388371/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (11377462997/20000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (80893/125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 46, 47, 49, 57, 58, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [17, 62, 70, 65, 47], ⟨149, true, (110427/1000000)⟩⟩, ⟨.polynomial 68, [68, 64, 21, 66, 46], ⟨157, true, (26487/250000)⟩⟩, ⟨.polynomial 69, [15, 63, 41, 65, 27], ⟨479, true, (5229/40000)⟩⟩, ⟨.polynomial 70, [16, 63, 14, 0, 27], ⟨478, true, (226577/1000000)⟩⟩, ⟨.polynomial 71, [74, 64, 14, 65, 28], ⟨189, true, (29439/200000)⟩⟩, ⟨.polynomial 20, [42, 26, 70, 27, 22, 83, 52], ⟨47, true, (215429/1000000)⟩⟩, ⟨.polynomial 22, [72, 22, 36, 44, 6, 79, 55], ⟨369, true, (122171/1000000)⟩⟩, ⟨.polynomial 72, [67, 24, 2, 20, 68, 9, 55], ⟨178, true, (83021/500000)⟩⟩]
def state13 : List Endpoint := [⟨178, true, (83021/500000)⟩, ⟨369, true, (122171/1000000)⟩, ⟨47, true, (215429/1000000)⟩, ⟨189, true, (29439/200000)⟩, ⟨478, true, (226577/1000000)⟩, ⟨479, true, (5229/40000)⟩, ⟨157, true, (26487/250000)⟩, ⟨149, true, (110427/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [74, 20, 34, 80, 13, 79, 61], ⟨168, true, (68853/500000)⟩⟩, ⟨.polynomial 73, [18, 43, 14, 82, 77, 16, 54], ⟨268, true, (5579/50000)⟩⟩, ⟨.polynomial 27, [47, 76, 81, 79, 83, 77, 62], ⟨456, true, (61551/250000)⟩⟩, ⟨.polynomial 27, [48, 77, 82, 80, 84, 78, 51], ⟨123, true, (456499/1000000)⟩⟩, ⟨.polynomial 28, [85, 32, 47, 81, 25, 78, 64], ⟨467, true, (196229/1000000)⟩⟩, ⟨.polynomial 29, [95, 76, 91, 82, 28, 78, 70], ⟨357, true, (225721/1000000)⟩⟩, ⟨.polynomial 74, [92, 23, 28, 79, 91, 77, 71], ⟨578, true, (96969/500000)⟩⟩, ⟨.polynomial 75, [50, 14, 46, 32, 21, 78, 43], ⟨279, true, (215799/1000000)⟩⟩]
def state14 : List Endpoint := [⟨279, true, (215799/1000000)⟩, ⟨578, true, (96969/500000)⟩, ⟨357, true, (225721/1000000)⟩, ⟨467, true, (196229/1000000)⟩, ⟨123, true, (456499/1000000)⟩, ⟨456, true, (61551/250000)⟩, ⟨268, true, (5579/50000)⟩, ⟨168, true, (68853/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [101, 14, 33, 94, 100, 17, 73], ⟨257, true, (147719/1000000)⟩⟩, ⟨.polynomial 76, [6, 78, 25, 80, 81, 35, 44], ⟨157, true, (6191/50000)⟩⟩, ⟨.polynomial 77, [35, 49, 81, 24, 31, 48, 45], ⟨127, true, (130369/500000)⟩⟩, ⟨.polynomial 33, [88, 79, 24, 16, 87, 80, 61], ⟨379, true, (124991/1000000)⟩⟩, ⟨.polynomial 78, [14, 41, 83], ⟨14, true, (123877/250000)⟩⟩, ⟨.polynomial 37, [99, 42, 3], ⟨15, true, (403899/1000000)⟩⟩, ⟨.polynomial 38, [51, 97, 13], ⟨18, true, (210591/500000)⟩⟩, ⟨.polynomial 39, [11, 72, 92], ⟨234, true, (30873/125000)⟩⟩]
def state15 : List Endpoint := [⟨234, true, (30873/125000)⟩, ⟨18, true, (210591/500000)⟩, ⟨15, true, (403899/1000000)⟩, ⟨14, true, (123877/250000)⟩, ⟨379, true, (124991/1000000)⟩, ⟨127, true, (130369/500000)⟩, ⟨157, true, (6191/50000)⟩, ⟨257, true, (147719/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [58, 30, 17], ⟨239, true, (230363/500000)⟩⟩, ⟨.polynomial 40, [98, 96, 14], ⟨245, true, (108051/250000)⟩⟩, ⟨.polynomial 80, [99, 61, 13], ⟨247, true, (99881/250000)⟩⟩, ⟨.polynomial 81, [0, 11, 24], ⟨249, true, (11657/15625)⟩⟩, ⟨.polynomial 82, [11, 9, 10], ⟨125, true, (532277/1000000)⟩⟩, ⟨.polynomial 42, [100, 19, 62], ⟨258, true, (211063/500000)⟩⟩, ⟨.polynomial 43, [13, 14, 53], ⟨259, true, (492941/1000000)⟩⟩, ⟨.polynomial 83, [66, 21, 63], ⟨278, true, (5621/15625)⟩⟩]
def state16 : List Endpoint := [⟨278, true, (5621/15625)⟩, ⟨259, true, (492941/1000000)⟩, ⟨258, true, (211063/500000)⟩, ⟨125, true, (532277/1000000)⟩, ⟨249, true, (11657/15625)⟩, ⟨247, true, (99881/250000)⟩, ⟨245, true, (108051/250000)⟩, ⟨239, true, (230363/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 84, [22, 38, 68], ⟨289, true, (478943/1000000)⟩⟩, ⟨.polynomial 44, [102, 99, 61], ⟨346, true, (52263/250000)⟩⟩, ⟨.polynomial 46, [97, 21, 52], ⟨146, true, (216577/500000)⟩⟩, ⟨.polynomial 47, [98, 31, 27], ⟨148, true, (485619/1000000)⟩⟩, ⟨.polynomial 85, [23, 33, 67], ⟨469, true, (88007/200000)⟩⟩, ⟨.polynomial 86, [19, 22, 29], ⟨158, true, (2419/5000)⟩⟩, ⟨.polynomial 87, [2, 66], ⟨468, true, (227871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [98, 5, 118, 120, 117, 25, 40], ⟨567, true, (2211/20000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (2211/20000)⟩, ⟨468, true, (227871/1000000)⟩, ⟨158, true, (2419/5000)⟩, ⟨469, true, (88007/200000)⟩, ⟨148, true, (485619/1000000)⟩, ⟨146, true, (216577/500000)⟩, ⟨346, true, (52263/250000)⟩, ⟨289, true, (478943/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨567, true, (2211/20000)⟩, ⟨468, true, (227871/1000000)⟩, ⟨158, true, (2419/5000)⟩, ⟨469, true, (88007/200000)⟩, ⟨148, true, (485619/1000000)⟩, ⟨146, true, (216577/500000)⟩, ⟨346, true, (52263/250000)⟩, ⟨289, true, (478943/1000000)⟩, ⟨278, true, (5621/15625)⟩, ⟨259, true, (492941/1000000)⟩, ⟨258, true, (211063/500000)⟩, ⟨125, true, (532277/1000000)⟩, ⟨249, true, (11657/15625)⟩, ⟨247, true, (99881/250000)⟩, ⟨245, true, (108051/250000)⟩, ⟨239, true, (230363/500000)⟩, ⟨234, true, (30873/125000)⟩, ⟨18, true, (210591/500000)⟩, ⟨15, true, (403899/1000000)⟩, ⟨14, true, (123877/250000)⟩, ⟨379, true, (124991/1000000)⟩, ⟨127, true, (130369/500000)⟩, ⟨157, true, (6191/50000)⟩, ⟨257, true, (147719/1000000)⟩, ⟨279, true, (215799/1000000)⟩, ⟨467, true, (196229/1000000)⟩, ⟨123, true, (456499/1000000)⟩, ⟨456, true, (61551/250000)⟩, ⟨268, true, (5579/50000)⟩, ⟨168, true, (68853/500000)⟩, ⟨178, true, (83021/500000)⟩, ⟨369, true, (122171/1000000)⟩, ⟨47, true, (215429/1000000)⟩, ⟨189, true, (29439/200000)⟩, ⟨479, true, (5229/40000)⟩, ⟨149, true, (110427/1000000)⟩, ⟨139, true, (160609/1000000)⟩, ⟨248, true, (99987/500000)⟩, ⟨358, true, (48663/500000)⟩, ⟨389, true, (8981/62500)⟩, ⟨138, true, (161117/1000000)⟩, ⟨126, true, (27527/125000)⟩, ⟨569, true, (175283/500000)⟩, ⟨124, true, (76107/100000)⟩, ⟨367, true, (7121/62500)⟩, ⟨17, true, (187079/1000000)⟩, ⟨469, false, (556327/1000000)⟩, ⟨146, false, (542969/1000000)⟩, ⟨16, true, (47619/250000)⟩, ⟨456, false, (351281/1000000)⟩, ⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨459, false, (136170811969/500000000000)⟩, ⟨349, false, (39800271497/50000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨128, false, (12478455601/15625000000)⟩, ⟨125, false, (196212975709/250000000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨245, false, (33580026417/62500000000)⟩, ⟨237, false, (28810346457/50000000000)⟩, ⟨123, false, (65132659549/100000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨234, false, (12673706399/20000000000)⟩, ⟨18, false, (186773/250000)⟩, ⟨15, false, (15835922351/25000000000)⟩, ⟨14, false, (186773/250000)⟩, ⟨35, false, (434441102573/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (4493787093/31250000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80893/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (659021544701/1000000000000)⟩, ⟨129, true, (55249032783/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 42, 43, 44, 45, 47, 48, 57, 59, 61, 67, 68, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 120, 123, 124, 125, 126] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [66, 71, 45, 32, 85, 76, 40], ⟨378, true, (112641/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 23, 46, 85, 87, 80, 42], ⟨267, true, (111677/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 31, 84, 50, 91, 28, 83], ⟨236, true, (138249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [64, 77, 44, 0, 13, 41, 5], ⟨568, true, (112867/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [65, 78, 45, 1, 12, 3, 34], ⟨678, true, (79629/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 79, 46, 2, 29, 25, 74], ⟨679, true, (2427/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [67, 80, 47, 3, 13, 45, 39], ⟨689, true, (192307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [67, 51, 5, 4, 85, 43, 76], ⟨169, true, (109563/1000000)⟩⟩]
def state18 : List Endpoint := [⟨169, true, (109563/1000000)⟩, ⟨689, true, (192307/1000000)⟩, ⟨679, true, (2427/20000)⟩, ⟨678, true, (79629/500000)⟩, ⟨568, true, (112867/500000)⟩, ⟨236, true, (138249/1000000)⟩, ⟨267, true, (111677/1000000)⟩, ⟨378, true, (112641/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 35, 87, 88, 95, 27, 26], ⟨16, true, (108243/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [68, 36, 88, 89, 52, 20], ⟨126, true, (22387/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [69, 37, 89, 90, 22, 19], ⟨269, true, (214461/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 16, 1, 91, 92, 87, 51], ⟨368, true, (100293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 83, 33, 25, 70], ⟨127, false, (94003/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [71, 84, 34, 26, 70, 91], ⟨279, false, (164103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 85, 35, 27, 30, 91], ⟨347, true, (164797/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [73, 86, 36, 28, 41, 69], ⟨137, false, (321791/1000000)⟩⟩]
def state19 : List Endpoint := [⟨137, false, (321791/1000000)⟩, ⟨347, true, (164797/500000)⟩, ⟨279, false, (164103/500000)⟩, ⟨127, false, (94003/250000)⟩, ⟨368, true, (100293/1000000)⟩, ⟨269, true, (214461/1000000)⟩, ⟨126, true, (22387/100000)⟩, ⟨16, true, (108243/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 87, 37, 29, 97, 92, 56], ⟨378, true, (124333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [75, 88, 38, 30, 32, 70, 53], ⟨379, false, (221399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [76, 89, 39, 31, 55, 22], ⟨478, true, (48959/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 53, 39, 4, 93, 24, 11], ⟨167, true, (15327/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [67, 0, 45, 91, 92, 90, 62], ⟨579, true, (34279/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [67, 15, 55, 46, 64, 11, 99], ⟨127, true, (55809/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [72, 90, 56, 3, 41, 39, 105], ⟨17, true, (214199/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,4, true⟩, [73, 91, 57, 4, 99, 76], ⟨347, false, (50899/100000)⟩⟩]
def state20 : List Endpoint := [⟨347, false, (50899/100000)⟩, ⟨17, true, (214199/1000000)⟩, ⟨127, true, (55809/200000)⟩, ⟨579, true, (34279/250000)⟩, ⟨167, true, (15327/100000)⟩, ⟨478, true, (48959/200000)⟩, ⟨379, false, (221399/1000000)⟩, ⟨378, true, (124333/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨347, false, (50899/100000)⟩, ⟨17, true, (214199/1000000)⟩, ⟨127, true, (55809/200000)⟩, ⟨579, true, (34279/250000)⟩, ⟨478, true, (48959/200000)⟩, ⟨379, false, (221399/1000000)⟩, ⟨378, true, (124333/1000000)⟩, ⟨137, false, (321791/1000000)⟩, ⟨347, true, (164797/500000)⟩, ⟨279, false, (164103/500000)⟩, ⟨127, false, (94003/250000)⟩, ⟨368, true, (100293/1000000)⟩, ⟨269, true, (214461/1000000)⟩, ⟨16, true, (108243/500000)⟩, ⟨169, true, (109563/1000000)⟩, ⟨689, true, (192307/1000000)⟩, ⟨679, true, (2427/20000)⟩, ⟨678, true, (79629/500000)⟩, ⟨568, true, (112867/500000)⟩, ⟨236, true, (138249/1000000)⟩, ⟨267, true, (111677/1000000)⟩, ⟨567, true, (2211/20000)⟩, ⟨468, true, (227871/1000000)⟩, ⟨469, true, (88007/200000)⟩, ⟨146, true, (216577/500000)⟩, ⟨346, true, (52263/250000)⟩, ⟨245, true, (108051/250000)⟩, ⟨234, true, (30873/125000)⟩, ⟨379, true, (124991/1000000)⟩, ⟨157, true, (6191/50000)⟩, ⟨257, true, (147719/1000000)⟩, ⟨467, true, (196229/1000000)⟩, ⟨123, true, (456499/1000000)⟩, ⟨268, true, (5579/50000)⟩, ⟨168, true, (68853/500000)⟩, ⟨178, true, (83021/500000)⟩, ⟨369, true, (122171/1000000)⟩, ⟨47, true, (215429/1000000)⟩, ⟨479, true, (5229/40000)⟩, ⟨149, true, (110427/1000000)⟩, ⟨139, true, (160609/1000000)⟩, ⟨138, true, (161117/1000000)⟩, ⟨469, false, (556327/1000000)⟩, ⟨146, false, (542969/1000000)⟩, ⟨456, false, (351281/1000000)⟩, ⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨459, false, (136170811969/500000000000)⟩, ⟨349, false, (39800271497/50000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨128, false, (12478455601/15625000000)⟩, ⟨125, false, (196212975709/250000000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨245, false, (33580026417/62500000000)⟩, ⟨123, false, (65132659549/100000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨234, false, (12673706399/20000000000)⟩, ⟨18, false, (186773/250000)⟩, ⟨15, false, (15835922351/25000000000)⟩, ⟨14, false, (186773/250000)⟩, ⟨35, false, (434441102573/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (4493787093/31250000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80893/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (659021544701/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 38, 40, 44, 46, 47, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 64, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [45, 62, 38, 4, 71, 41, 40], ⟨137, true, (230639/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [46, 63, 39, 5, 26, 12, 37], ⟨367, true, (7727/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [47, 64, 40, 6, 26, 36, 16], ⟨167, true, (32103/200000)⟩⟩, ⟨.polynomial 50, [23, 0], ⟨124, true, (389521/500000)⟩⟩, ⟨.polynomial 88, [41, 5, 69], ⟨14, true, (130657/250000)⟩⟩, ⟨.polynomial 89, [18, 80, 39], ⟨18, true, (55899/125000)⟩⟩, ⟨.polynomial 90, [25, 26, 4], ⟨237, true, (186779/500000)⟩⟩, ⟨.polynomial 55, [26, 19, 43], ⟨239, true, (474881/1000000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (474881/1000000)⟩, ⟨237, true, (186779/500000)⟩, ⟨18, true, (55899/125000)⟩, ⟨14, true, (130657/250000)⟩, ⟨124, true, (389521/500000)⟩, ⟨167, true, (32103/200000)⟩, ⟨367, true, (7727/62500)⟩, ⟨137, true, (230639/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [81, 28, 39], ⟨247, true, (200453/500000)⟩⟩, ⟨.polynomial 91, [82, 21, 32], ⟨249, true, (93437/125000)⟩⟩, ⟨.polynomial 92, [40, 12, 39], ⟨125, true, (68823/125000)⟩⟩, ⟨.polynomial 3, [83, 44, 29], ⟨258, true, (215157/500000)⟩⟩, ⟨.polynomial 58, [32, 45, 29], ⟨278, true, (76503/200000)⟩⟩, ⟨.polynomial 59, [46, 25, 28], ⟨289, true, (129587/250000)⟩⟩, ⟨.polynomial 60, [22, 42, 52], ⟨349, true, (58531/100000)⟩⟩, ⟨.polynomial 93, [58, 80, 12], ⟨467, false, (144727/500000)⟩⟩]
def state22 : List Endpoint := [⟨467, false, (144727/500000)⟩, ⟨349, true, (58531/100000)⟩, ⟨289, true, (129587/250000)⟩, ⟨278, true, (76503/200000)⟩, ⟨258, true, (215157/500000)⟩, ⟨125, true, (68823/125000)⟩, ⟨249, true, (93437/125000)⟩, ⟨247, true, (200453/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 61, [81, 20, 51], ⟨148, true, (503837/1000000)⟩⟩, ⟨.polynomial 94, [48, 55, 33], ⟨469, true, (28019/62500)⟩⟩, ⟨.polynomial 4, [22, 56, 80], ⟨489, true, (11713/25000)⟩⟩, ⟨.polynomial 95, [48, 40, 16], ⟨156, true, (78977/200000)⟩⟩, ⟨.polynomial 62, [41, 23, 36], ⟨569, true, (46127/125000)⟩⟩, ⟨.polynomial 6, [17, 93, 94, 10, 75], ⟨126, true, (4603/20000)⟩⟩, ⟨.polynomial 8, [54, 92, 96, 93, 79], ⟨138, true, (81857/500000)⟩⟩, ⟨.polynomial 9, [97, 8, 15, 93, 80], ⟨389, true, (77797/500000)⟩⟩]
def state23 : List Endpoint := [⟨389, true, (77797/500000)⟩, ⟨138, true, (81857/500000)⟩, ⟨126, true, (4603/20000)⟩, ⟨569, true, (46127/125000)⟩, ⟨156, true, (78977/200000)⟩, ⟨489, true, (11713/25000)⟩, ⟨469, true, (28019/62500)⟩, ⟨148, true, (503837/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [51, 5, 14, 94, 72], ⟨248, true, (3636/15625)⟩⟩, ⟨.polynomial 66, [51, 90, 16, 92, 78], ⟨457, true, (22531/200000)⟩⟩, ⟨.polynomial 96, [105, 65, 102, 22, 86], ⟨129, true, (110723/1000000)⟩⟩, ⟨.polynomial 67, [59, 90, 0, 26, 37], ⟨139, true, (90411/500000)⟩⟩, ⟨.polynomial 13, [24, 92, 1, 95, 79], ⟨149, true, (56299/500000)⟩⟩, ⟨.polynomial 97, [102, 8, 101, 11, 73], ⟨269, true, (216381/1000000)⟩⟩, ⟨.polynomial 98, [103, 47, 50, 52, 14], ⟨268, true, (27817/200000)⟩⟩, ⟨.polynomial 99, [24, 96, 22, 30, 41], ⟨347, true, (338301/1000000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (338301/1000000)⟩, ⟨268, true, (27817/200000)⟩, ⟨269, true, (216381/1000000)⟩, ⟨149, true, (56299/500000)⟩, ⟨139, true, (90411/500000)⟩, ⟨129, true, (110723/1000000)⟩, ⟨457, true, (22531/200000)⟩, ⟨248, true, (3636/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 100, [25, 95, 34, 60, 39], ⟨279, true, (54087/250000)⟩⟩, ⟨.polynomial 69, [24, 96, 0, 98, 43], ⟨479, true, (76333/500000)⟩⟩, ⟨.polynomial 70, [25, 96, 21, 0, 43], ⟨478, true, (36441/125000)⟩⟩, ⟨.polynomial 71, [8, 97, 21, 98, 44], ⟨189, true, (44563/250000)⟩⟩, ⟨.polynomial 101, [1, 112, 98, 31, 2, 30, 81], ⟨17, true, (21723/100000)⟩⟩, ⟨.polynomial 102, [69, 112, 14, 115, 111, 50, 87], ⟨36, true, (48717/500000)⟩⟩, ⟨.polynomial 103, [107, 111, 18, 65, 106, 64, 91], ⟨356, true, (45573/200000)⟩⟩, ⟨.polynomial 22, [107, 29, 53, 66, 11, 112, 92], ⟨369, true, (130557/1000000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (130557/1000000)⟩, ⟨356, true, (45573/200000)⟩, ⟨36, true, (48717/500000)⟩, ⟨17, true, (21723/100000)⟩, ⟨189, true, (44563/250000)⟩, ⟨478, true, (36441/125000)⟩, ⟨479, true, (76333/500000)⟩, ⟨279, true, (54087/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨369, true, (130557/1000000)⟩, ⟨356, true, (45573/200000)⟩, ⟨36, true, (48717/500000)⟩, ⟨17, true, (21723/100000)⟩, ⟨189, true, (44563/250000)⟩, ⟨478, true, (36441/125000)⟩, ⟨479, true, (76333/500000)⟩, ⟨347, true, (338301/1000000)⟩, ⟨268, true, (27817/200000)⟩, ⟨269, true, (216381/1000000)⟩, ⟨149, true, (56299/500000)⟩, ⟨139, true, (90411/500000)⟩, ⟨129, true, (110723/1000000)⟩, ⟨457, true, (22531/200000)⟩, ⟨248, true, (3636/15625)⟩, ⟨389, true, (77797/500000)⟩, ⟨138, true, (81857/500000)⟩, ⟨126, true, (4603/20000)⟩, ⟨569, true, (46127/125000)⟩, ⟨156, true, (78977/200000)⟩, ⟨148, true, (503837/1000000)⟩, ⟨289, true, (129587/250000)⟩, ⟨258, true, (215157/500000)⟩, ⟨125, true, (68823/125000)⟩, ⟨247, true, (200453/500000)⟩, ⟨14, true, (130657/250000)⟩, ⟨124, true, (389521/500000)⟩, ⟨167, true, (32103/200000)⟩, ⟨137, true, (230639/1000000)⟩, ⟨347, false, (50899/100000)⟩, ⟨379, false, (221399/1000000)⟩, ⟨378, true, (124333/1000000)⟩, ⟨368, true, (100293/1000000)⟩, ⟨16, true, (108243/500000)⟩, ⟨689, true, (192307/1000000)⟩, ⟨679, true, (2427/20000)⟩, ⟨678, true, (79629/500000)⟩, ⟨236, true, (138249/1000000)⟩, ⟨267, true, (111677/1000000)⟩, ⟨245, true, (108051/250000)⟩, ⟨234, true, (30873/125000)⟩, ⟨157, true, (6191/50000)⟩, ⟨469, false, (556327/1000000)⟩, ⟨146, false, (542969/1000000)⟩, ⟨456, false, (351281/1000000)⟩, ⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨459, false, (136170811969/500000000000)⟩, ⟨349, false, (39800271497/50000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨128, false, (12478455601/15625000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨245, false, (33580026417/62500000000)⟩, ⟨123, false, (65132659549/100000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨234, false, (12673706399/20000000000)⟩, ⟨18, false, (186773/250000)⟩, ⟨15, false, (15835922351/25000000000)⟩, ⟨14, false, (186773/250000)⟩, ⟨35, false, (434441102573/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80893/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (659021544701/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 28, 29, 31, 35, 36, 37, 39, 40, 45, 46, 51, 53, 55, 56, 57, 59, 60, 66, 67, 69, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [61, 26, 4, 24, 62, 14, 51], ⟨178, true, (189093/1000000)⟩⟩, ⟨.polynomial 23, [67, 23, 33, 24, 17, 71, 56], ⟨168, true, (147801/1000000)⟩⟩, ⟨.polynomial 27, [41, 68, 72, 71, 73, 69, 56], ⟨456, true, (248213/1000000)⟩⟩, ⟨.polynomial 27, [42, 69, 73, 72, 74, 70, 47], ⟨123, true, (18409/40000)⟩⟩, ⟨.polynomial 28, [75, 32, 42, 73, 28, 70, 58], ⟨467, true, (203171/1000000)⟩⟩, ⟨.polynomial 104, [31, 37, 25, 42, 19, 71, 55], ⟨346, true, (212151/1000000)⟩⟩, ⟨.polynomial 75, [44, 16, 41, 32, 15, 70, 49], ⟨279, true, (234331/1000000)⟩⟩, ⟨.polynomial 105, [85, 26, 32, 77, 84, 4, 59], ⟨56, true, (52347/250000)⟩⟩]
def state26 : List Endpoint := [⟨56, true, (52347/250000)⟩, ⟨279, true, (234331/1000000)⟩, ⟨346, true, (212151/1000000)⟩, ⟨467, true, (203171/1000000)⟩, ⟨123, true, (18409/40000)⟩, ⟨456, true, (248213/1000000)⟩, ⟨168, true, (147801/1000000)⟩, ⟨178, true, (189093/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [86, 49, 34, 83, 85, 21, 67], ⟨257, true, (157241/1000000)⟩⟩, ⟨.polynomial 76, [6, 71, 27, 73, 74, 36, 51], ⟨157, true, (130013/1000000)⟩⟩, ⟨.polynomial 106, [50, 71, 78, 3, 82, 16, 40], ⟨248, true, (266307/1000000)⟩⟩, ⟨.polynomial 33, [80, 72, 27, 17, 79, 73, 57], ⟨379, true, (130391/1000000)⟩⟩, ⟨.polynomial 107, [38, 73, 76, 33, 36, 16, 57], ⟨127, true, (144923/500000)⟩⟩, ⟨.polynomial 39, [9, 65, 82], ⟨234, true, (25071/100000)⟩⟩, ⟨.polynomial 108, [51, 31, 80], ⟨123, true, (461399/1000000)⟩⟩, ⟨.polynomial 40, [86, 85, 12], ⟨245, true, (434213/1000000)⟩⟩]
def state27 : List Endpoint := [⟨245, true, (434213/1000000)⟩, ⟨123, true, (461399/1000000)⟩, ⟨234, true, (25071/100000)⟩, ⟨127, true, (144923/500000)⟩, ⟨379, true, (130391/1000000)⟩, ⟨248, true, (266307/1000000)⟩, ⟨157, true, (130013/1000000)⟩, ⟨257, true, (157241/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 109, [0, 67, 63], ⟨259, false, (713647/1000000)⟩⟩, ⟨.polynomial 110, [41, 4, 81], ⟨124, true, (97969/125000)⟩⟩, ⟨.polynomial 110, [70, 5, 82], ⟨247, false, (48569/100000)⟩⟩, ⟨.polynomial 80, [90, 57, 14], ⟨247, true, (50981/125000)⟩⟩, ⟨.polynomial 81, [0, 71, 26], ⟨279, false, (78751/250000)⟩⟩, ⟨.polynomial 81, [1, 14, 27], ⟨249, true, (158969/200000)⟩⟩, ⟨.polynomial 82, [13, 9, 12], ⟨125, true, (5771/10000)⟩⟩, ⟨.polynomial 111, [40, 31, 21], ⟨128, true, (129259/250000)⟩⟩]
def state28 : List Endpoint := [⟨128, true, (129259/250000)⟩, ⟨125, true, (5771/10000)⟩, ⟨249, true, (158969/200000)⟩, ⟨279, false, (78751/250000)⟩, ⟨247, true, (50981/125000)⟩, ⟨247, false, (48569/100000)⟩, ⟨124, true, (97969/125000)⟩, ⟨259, false, (713647/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 83, [62, 32, 60], ⟨278, true, (20501/50000)⟩⟩, ⟨.polynomial 84, [33, 34, 59], ⟨289, true, (547773/1000000)⟩⟩, ⟨.polynomial 112, [33, 54, 90], ⟨134, true, (33097/50000)⟩⟩, ⟨.polynomial 46, [91, 22, 54], ⟨146, true, (228343/500000)⟩⟩, ⟨.polynomial 47, [92, 33, 27], ⟨148, true, (573621/1000000)⟩⟩, ⟨.polynomial 85, [24, 71, 64], ⟨479, false, (115903/500000)⟩⟩, ⟨.polynomial 87, [1, 73], ⟨468, true, (53833/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 32, 23, 33, 105, 42, 94], ⟨169, true, (114163/1000000)⟩⟩]
def state29 : List Endpoint := [⟨169, true, (114163/1000000)⟩, ⟨468, true, (53833/200000)⟩, ⟨479, false, (115903/500000)⟩, ⟨148, true, (573621/1000000)⟩, ⟨146, true, (228343/500000)⟩, ⟨134, true, (33097/50000)⟩, ⟨289, true, (547773/1000000)⟩, ⟨278, true, (20501/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨169, true, (114163/1000000)⟩, ⟨468, true, (53833/200000)⟩, ⟨479, false, (115903/500000)⟩, ⟨148, true, (573621/1000000)⟩, ⟨146, true, (228343/500000)⟩, ⟨134, true, (33097/50000)⟩, ⟨289, true, (547773/1000000)⟩, ⟨278, true, (20501/50000)⟩, ⟨128, true, (129259/250000)⟩, ⟨125, true, (5771/10000)⟩, ⟨249, true, (158969/200000)⟩, ⟨279, false, (78751/250000)⟩, ⟨247, true, (50981/125000)⟩, ⟨247, false, (48569/100000)⟩, ⟨124, true, (97969/125000)⟩, ⟨259, false, (713647/1000000)⟩, ⟨245, true, (434213/1000000)⟩, ⟨123, true, (461399/1000000)⟩, ⟨234, true, (25071/100000)⟩, ⟨127, true, (144923/500000)⟩, ⟨379, true, (130391/1000000)⟩, ⟨248, true, (266307/1000000)⟩, ⟨157, true, (130013/1000000)⟩, ⟨257, true, (157241/1000000)⟩, ⟨279, true, (234331/1000000)⟩, ⟨346, true, (212151/1000000)⟩, ⟨467, true, (203171/1000000)⟩, ⟨456, true, (248213/1000000)⟩, ⟨168, true, (147801/1000000)⟩, ⟨178, true, (189093/1000000)⟩, ⟨369, true, (130557/1000000)⟩, ⟨17, true, (21723/100000)⟩, ⟨189, true, (44563/250000)⟩, ⟨479, true, (76333/500000)⟩, ⟨347, true, (338301/1000000)⟩, ⟨149, true, (56299/500000)⟩, ⟨139, true, (90411/500000)⟩, ⟨129, true, (110723/1000000)⟩, ⟨389, true, (77797/500000)⟩, ⟨138, true, (81857/500000)⟩, ⟨126, true, (4603/20000)⟩, ⟨347, false, (50899/100000)⟩, ⟨378, true, (124333/1000000)⟩, ⟨16, true, (108243/500000)⟩, ⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨349, false, (39800271497/50000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨128, false, (12478455601/15625000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨245, false, (33580026417/62500000000)⟩, ⟨123, false, (65132659549/100000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨234, false, (12673706399/20000000000)⟩, ⟨18, false, (186773/250000)⟩, ⟨15, false, (15835922351/25000000000)⟩, ⟨14, false, (186773/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 35, 36, 38, 39, 42, 43, 44, 47, 48, 49, 61, 63, 65, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 22, 31, 70, 71, 65, 40], ⟨267, true, (7071/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 29, 69, 44, 74, 18, 68], ⟨236, true, (138859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 65, 42, 0, 9, 44, 31], ⟨678, true, (178931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 66, 43, 1, 27, 23, 62], ⟨679, true, (15799/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [56, 67, 44, 2, 10, 42, 36], ⟨689, true, (108211/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [56, 32, 70, 71, 19, 14], ⟨126, true, (47111/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 10, 0, 72, 73, 70, 45], ⟨368, true, (100571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [57, 68, 26, 19, 57], ⟨127, false, (45961/125000)⟩⟩]
def state30 : List Endpoint := [⟨127, false, (45961/125000)⟩, ⟨368, true, (100571/1000000)⟩, ⟨126, true, (47111/200000)⟩, ⟨689, true, (108211/500000)⟩, ⟨679, true, (15799/125000)⟩, ⟨678, true, (178931/1000000)⟩, ⟨236, true, (138859/1000000)⟩, ⟨267, true, (7071/62500)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [58, 69, 27, 20, 25, 55], ⟨137, false, (15653/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 70, 28, 21, 76, 73, 48], ⟨378, true, (25241/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [60, 71, 29, 22, 31, 13], ⟨478, true, (74469/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [61, 72, 30, 23, 19, 56], ⟨178, false, (63213/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [25, 38, 11, 78, 26, 31], ⟨126, true, (47613/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,8, false⟩, [26, 39, 12, 79, 34, 20], ⟨268, true, (140543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [27, 40, 13, 80, 24, 38], ⟨269, true, (230019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,4, true⟩, [28, 41, 14, 81, 69, 56], ⟨346, false, (462199/1000000)⟩⟩]
def state31 : List Endpoint := [⟨346, false, (462199/1000000)⟩, ⟨269, true, (230019/1000000)⟩, ⟨268, true, (140543/1000000)⟩, ⟨126, true, (47613/200000)⟩, ⟨178, false, (63213/250000)⟩, ⟨478, true, (74469/250000)⟩, ⟨378, true, (25241/200000)⟩, ⟨137, false, (15653/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [29, 42, 15, 82, 65, 18], ⟨469, false, (274159/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [30, 43, 16, 83, 9, 78], ⟨167, false, (189971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [31, 44, 17, 84, 66, 21, 47], ⟨168, false, (144923/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, true⟩, [32, 45, 18, 85, 30, 52], ⟨679, false, (145749/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [3, 16, 53, 46, 34, 7, 57], ⟨127, true, (301317/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [4, 17, 54, 47, 31, 6], ⟨279, true, (247261/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,4, true⟩, [66, 80, 55, 11, 86, 68], ⟨347, false, (239781/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [67, 81, 56, 12, 28, 62, 59], ⟨137, true, (120653/500000)⟩⟩]
def state32 : List Endpoint := [⟨137, true, (120653/500000)⟩, ⟨347, false, (239781/500000)⟩, ⟨279, true, (247261/1000000)⟩, ⟨127, true, (301317/1000000)⟩, ⟨679, false, (145749/1000000)⟩, ⟨168, false, (144923/500000)⟩, ⟨167, false, (189971/1000000)⟩, ⟨469, false, (274159/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨137, true, (120653/500000)⟩, ⟨347, false, (239781/500000)⟩, ⟨279, true, (247261/1000000)⟩, ⟨127, true, (301317/1000000)⟩, ⟨679, false, (145749/1000000)⟩, ⟨168, false, (144923/500000)⟩, ⟨167, false, (189971/1000000)⟩, ⟨469, false, (274159/500000)⟩, ⟨346, false, (462199/1000000)⟩, ⟨268, true, (140543/1000000)⟩, ⟨178, false, (63213/250000)⟩, ⟨478, true, (74469/250000)⟩, ⟨378, true, (25241/200000)⟩, ⟨137, false, (15653/50000)⟩, ⟨127, false, (45961/125000)⟩, ⟨368, true, (100571/1000000)⟩, ⟨689, true, (108211/500000)⟩, ⟨679, true, (15799/125000)⟩, ⟨678, true, (178931/1000000)⟩, ⟨236, true, (138859/1000000)⟩, ⟨267, true, (7071/62500)⟩, ⟨169, true, (114163/1000000)⟩, ⟨468, true, (53833/200000)⟩, ⟨146, true, (228343/500000)⟩, ⟨247, true, (50981/125000)⟩, ⟨259, false, (713647/1000000)⟩, ⟨245, true, (434213/1000000)⟩, ⟨234, true, (25071/100000)⟩, ⟨248, true, (266307/1000000)⟩, ⟨157, true, (130013/1000000)⟩, ⟨257, true, (157241/1000000)⟩, ⟨346, true, (212151/1000000)⟩, ⟨467, true, (203171/1000000)⟩, ⟨168, true, (147801/1000000)⟩, ⟨369, true, (130557/1000000)⟩, ⟨479, true, (76333/500000)⟩, ⟨347, true, (338301/1000000)⟩, ⟨149, true, (56299/500000)⟩, ⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨14, false, (186773/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 36, 39, 40, 42, 45, 46, 47, 49, 50, 52, 54, 57, 58, 59, 68, 69, 71, 73, 74, 77, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 96] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [38, 45, 35, 11, 31, 15, 34], ⟨367, true, (64851/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [39, 46, 36, 12, 24, 34, 22], ⟨167, true, (10623/62500)⟩⟩, ⟨.polynomial 90, [21, 22, 1], ⟨237, true, (381697/1000000)⟩⟩, ⟨.polynomial 113, [27, 6, 51], ⟨124, true, (160433/200000)⟩⟩, ⟨.polynomial 113, [46, 7, 52], ⟨247, false, (474219/1000000)⟩⟩, ⟨.polynomial 56, [58, 25, 37], ⟨247, true, (409307/1000000)⟩⟩, ⟨.polynomial 56, [1, 59, 26], ⟨467, false, (268083/1000000)⟩⟩, ⟨.polynomial 114, [1, 9, 42], ⟨249, true, (404617/500000)⟩⟩]
def state33 : List Endpoint := [⟨249, true, (404617/500000)⟩, ⟨467, false, (268083/1000000)⟩, ⟨247, true, (409307/1000000)⟩, ⟨247, false, (474219/1000000)⟩, ⟨124, true, (160433/200000)⟩, ⟨237, true, (381697/1000000)⟩, ⟨167, true, (10623/62500)⟩, ⟨367, true, (64851/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 114, [49, 2, 43], ⟨279, false, (62709/200000)⟩⟩, ⟨.polynomial 92, [39, 12, 38], ⟨125, true, (588571/1000000)⟩⟩, ⟨.polynomial 58, [30, 19, 28], ⟨278, true, (43261/100000)⟩⟩, ⟨.polynomial 115, [47, 11, 59], ⟨134, true, (672607/1000000)⟩⟩, ⟨.polynomial 93, [60, 44, 10], ⟨146, true, (466139/1000000)⟩⟩, ⟨.polynomial 94, [45, 48, 30], ⟨469, true, (482229/1000000)⟩⟩, ⟨.polynomial 116, [10, 34, 67, 17, 9], ⟨126, true, (250467/1000000)⟩⟩, ⟨.polynomial 96, [71, 52, 70, 11, 59], ⟨129, true, (7117/62500)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (7117/62500)⟩, ⟨126, true, (250467/1000000)⟩, ⟨469, true, (482229/1000000)⟩, ⟨146, true, (466139/1000000)⟩, ⟨134, true, (672607/1000000)⟩, ⟨278, true, (43261/100000)⟩, ⟨125, true, (588571/1000000)⟩, ⟨279, false, (62709/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 117, [1, 62, 0, 14, 30], ⟨169, true, (115989/1000000)⟩⟩, ⟨.polynomial 118, [70, 15, 37, 4, 10], ⟨126, true, (127841/500000)⟩⟩, ⟨.polynomial 98, [71, 36, 38, 40, 11], ⟨268, true, (35133/200000)⟩⟩, ⟨.polynomial 119, [72, 36, 39, 5, 12], ⟨269, true, (49471/200000)⟩⟩, ⟨.polynomial 120, [70, 42, 35, 7, 25], ⟨346, true, (49621/200000)⟩⟩, ⟨.polynomial 120, [71, 43, 36, 8, 29], ⟨168, true, (155587/1000000)⟩⟩, ⟨.polynomial 121, [72, 39, 21, 5, 28], ⟨369, true, (70533/500000)⟩⟩, ⟨.polynomial 99, [20, 71, 17, 23, 37], ⟨347, true, (365163/1000000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (365163/1000000)⟩, ⟨369, true, (70533/500000)⟩, ⟨168, true, (155587/1000000)⟩, ⟨346, true, (49621/200000)⟩, ⟨269, true, (49471/200000)⟩, ⟨268, true, (35133/200000)⟩, ⟨126, true, (127841/500000)⟩, ⟨169, true, (115989/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 69, [18, 70, 26, 72, 38], ⟨479, true, (83033/500000)⟩⟩, ⟨.polynomial 122, [19, 42, 45, 0, 16], ⟨467, true, (44983/200000)⟩⟩, ⟨.polynomial 123, [29, 71, 15, 72, 36], ⟨279, true, (269941/1000000)⟩⟩, ⟨.polynomial 124, [27, 72, 39, 73, 37], ⟨379, true, (33793/250000)⟩⟩, ⟨.polynomial 125, [76, 45, 2, 74, 34], ⟨479, true, (171981/1000000)⟩⟩, ⟨.polynomial 126, [3, 74, 0, 47, 33], ⟨478, true, (354649/1000000)⟩⟩, ⟨.polynomial 127, [28, 75, 76, 48, 34], ⟨178, true, (111313/500000)⟩⟩, ⟨.polynomial 127, [29, 76, 77, 49, 41], ⟨679, true, (64163/500000)⟩⟩]
def state36 : List Endpoint := [⟨679, true, (64163/500000)⟩, ⟨178, true, (111313/500000)⟩, ⟨478, true, (354649/1000000)⟩, ⟨479, true, (171981/1000000)⟩, ⟨379, true, (33793/250000)⟩, ⟨279, true, (269941/1000000)⟩, ⟨467, true, (44983/200000)⟩, ⟨479, true, (83033/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 127, [42, 36, 30, 77, 78], ⟨678, false, (226301/1000000)⟩⟩, ⟨.polynomial 128, [48, 2, 45, 11, 0], ⟨138, true, (92853/500000)⟩⟩, ⟨.polynomial 129, [26, 81, 18, 83, 59], ⟨149, true, (24059/200000)⟩⟩, ⟨.polynomial 130, [26, 73, 27, 80, 6], ⟨289, false, (770837/1000000)⟩⟩, ⟨.polynomial 131, [20, 4, 16, 82, 27], ⟨169, true, (29993/250000)⟩⟩, ⟨.polynomial 132, [14, 83, 9, 0, 41], ⟨139, true, (201277/1000000)⟩⟩, ⟨.polynomial 133, [76, 42, 24, 83, 9], ⟨689, false, (75241/250000)⟩⟩, ⟨.polynomial 134, [2, 84, 85, 55, 43], ⟨189, true, (214647/1000000)⟩⟩]
def state37 : List Endpoint := [⟨189, true, (214647/1000000)⟩, ⟨689, false, (75241/250000)⟩, ⟨139, true, (201277/1000000)⟩, ⟨169, true, (29993/250000)⟩, ⟨289, false, (770837/1000000)⟩, ⟨149, true, (24059/200000)⟩, ⟨138, true, (92853/500000)⟩, ⟨678, false, (226301/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨189, true, (214647/1000000)⟩, ⟨689, false, (75241/250000)⟩, ⟨139, true, (201277/1000000)⟩, ⟨289, false, (770837/1000000)⟩, ⟨149, true, (24059/200000)⟩, ⟨138, true, (92853/500000)⟩, ⟨679, true, (64163/500000)⟩, ⟨178, true, (111313/500000)⟩, ⟨478, true, (354649/1000000)⟩, ⟨479, true, (171981/1000000)⟩, ⟨379, true, (33793/250000)⟩, ⟨279, true, (269941/1000000)⟩, ⟨467, true, (44983/200000)⟩, ⟨347, true, (365163/1000000)⟩, ⟨346, true, (49621/200000)⟩, ⟨268, true, (35133/200000)⟩, ⟨126, true, (127841/500000)⟩, ⟨129, true, (7117/62500)⟩, ⟨469, true, (482229/1000000)⟩, ⟨146, true, (466139/1000000)⟩, ⟨134, true, (672607/1000000)⟩, ⟨278, true, (43261/100000)⟩, ⟨125, true, (588571/1000000)⟩, ⟨279, false, (62709/200000)⟩, ⟨467, false, (268083/1000000)⟩, ⟨247, true, (409307/1000000)⟩, ⟨124, true, (160433/200000)⟩, ⟨367, true, (64851/500000)⟩, ⟨347, false, (239781/500000)⟩, ⟨679, false, (145749/1000000)⟩, ⟨167, false, (189971/1000000)⟩, ⟨469, false, (274159/500000)⟩, ⟨178, false, (63213/250000)⟩, ⟨378, true, (25241/200000)⟩, ⟨137, false, (15653/50000)⟩, ⟨127, false, (45961/125000)⟩, ⟨368, true, (100571/1000000)⟩, ⟨678, true, (178931/1000000)⟩, ⟨236, true, (138859/1000000)⟩, ⟨267, true, (7071/62500)⟩, ⟨245, true, (434213/1000000)⟩, ⟨234, true, (25071/100000)⟩, ⟨248, true, (266307/1000000)⟩, ⟨257, true, (157241/1000000)⟩, ⟨489, false, (165708297881/250000000000)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨249, false, (437759/500000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨235, false, (149477/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 19, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 34, 36, 39, 41, 44, 46, 47, 50, 52, 53, 54, 55, 58, 59, 60, 66, 67, 68, 70, 78, 79, 80, 81, 82, 83, 85, 86, 88, 90, 91, 92, 93, 94] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 135, [51, 41, 10, 26, 2, 25, 47], ⟨137, true, (9783/40000)⟩⟩, ⟨.polynomial 136, [15, 44, 28, 41, 14, 56, 25], ⟨235, true, (241139/500000)⟩⟩, ⟨.polynomial 137, [10, 0, 35, 42, 56, 45, 30], ⟨258, true, (501421/1000000)⟩⟩, ⟨.polynomial 23, [56, 0, 39, 25, 8, 58, 52], ⟨168, true, (82351/500000)⟩⟩, ⟨.polynomial 138, [16, 21, 10, 30, 13, 20, 35], ⟨127, true, (314639/1000000)⟩⟩, ⟨.polynomial 139, [49, 40, 13, 22, 55, 31, 14], ⟨128, false, (748513/1000000)⟩⟩, ⟨.polynomial 140, [56, 22, 6, 45, 57, 21, 38], ⟨269, true, (63673/250000)⟩⟩, ⟨.polynomial 141, [44, 24, 14, 0, 3, 18, 37], ⟨289, true, (639761/1000000)⟩⟩]
def state38 : List Endpoint := [⟨289, true, (639761/1000000)⟩, ⟨269, true, (63673/250000)⟩, ⟨128, false, (748513/1000000)⟩, ⟨127, true, (314639/1000000)⟩, ⟨168, true, (82351/500000)⟩, ⟨258, true, (501421/1000000)⟩, ⟨235, true, (241139/500000)⟩, ⟨137, true, (9783/40000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 141, [38, 11, 45, 25, 15, 1, 19], ⟨168, false, (256947/1000000)⟩⟩, ⟨.polynomial 28, [65, 8, 48, 29, 34, 62, 33], ⟨123, true, (510689/1000000)⟩⟩, ⟨.polynomial 142, [5, 46, 17, 48, 31, 63, 4], ⟨367, true, (5493/40000)⟩⟩, ⟨.polynomial 143, [62, 49, 22, 64, 28, 0, 46], ⟨369, true, (145927/1000000)⟩⟩, ⟨.polynomial 30, [33, 16, 62, 38, 4, 64, 35], ⟨148, true, (296831/500000)⟩⟩, ⟨.polynomial 144, [66, 21, 49, 65, 18, 25, 41], ⟨168, true, (1403/8000)⟩⟩, ⟨.polynomial 145, [68, 30, 56, 67, 71, 33, 5], ⟨234, true, (71529/200000)⟩⟩, ⟨.polynomial 146, [0, 22, 69, 10, 72, 67, 49], ⟨248, true, (93857/250000)⟩⟩]
def state39 : List Endpoint := [⟨248, true, (93857/250000)⟩, ⟨234, true, (71529/200000)⟩, ⟨168, true, (1403/8000)⟩, ⟨148, true, (296831/500000)⟩, ⟨369, true, (145927/1000000)⟩, ⟨367, true, (5493/40000)⟩, ⟨123, true, (510689/1000000)⟩, ⟨168, false, (256947/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨248, true, (93857/250000)⟩, ⟨168, true, (1403/8000)⟩, ⟨148, true, (296831/500000)⟩, ⟨369, true, (145927/1000000)⟩, ⟨123, true, (510689/1000000)⟩, ⟨269, true, (63673/250000)⟩, ⟨689, false, (75241/250000)⟩, ⟨679, true, (64163/500000)⟩, ⟨178, true, (111313/500000)⟩, ⟨479, true, (171981/1000000)⟩, ⟨379, true, (33793/250000)⟩, ⟨268, true, (35133/200000)⟩, ⟨126, true, (127841/500000)⟩, ⟨469, true, (482229/1000000)⟩, ⟨146, true, (466139/1000000)⟩, ⟨279, false, (62709/200000)⟩, ⟨467, false, (268083/1000000)⟩, ⟨247, true, (409307/1000000)⟩, ⟨124, true, (160433/200000)⟩, ⟨679, false, (145749/1000000)⟩, ⟨368, true, (100571/1000000)⟩, ⟨236, true, (138859/1000000)⟩, ⟨267, true, (7071/62500)⟩, ⟨148, false, (91006325749/125000000000)⟩, ⟨134, false, (26756212907/31250000000)⟩, ⟨124, false, (108566965859/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 2, 3, 4, 6, 9, 17, 22, 23, 25, 26, 31, 32, 34, 35, 39, 40, 41, 42, 45, 52, 54, 55, 61, 62, 64, 66, 67, 69, 70, 72, 73] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 147, [30, 8, 22, 2, 17, 1, 16], ⟨128, true, (74441/125000)⟩⟩, ⟨.polynomial 148, [30, 6, 1, 4, 32, 14, 7], ⟨234, true, (81949/200000)⟩⟩, ⟨.polynomial 149, [0, 29, 20, 12, 6, 11, 26], ⟨279, true, (273727/1000000)⟩⟩, ⟨.polynomial 149, [27, 18, 1, 30, 7, 12, 21], ⟨379, false, (22209/125000)⟩⟩, ⟨.polynomial 150, [2, 11, 34, 14, 25, 13, 19], ⟨346, true, (70989/250000)⟩⟩, ⟨.polynomial 106, [3, 31, 34, 2, 36, 14, 1], ⟨248, true, (17911/40000)⟩⟩, ⟨.polynomial 151, [24, 32, 5, 15, 0, 33, 29], ⟨279, true, (300341/1000000)⟩⟩, ⟨.polynomial 151, [30, 22, 25, 33, 1, 34, 16], ⟨128, false, (651423/1000000)⟩⟩]
def state40 : List Endpoint := [⟨128, false, (651423/1000000)⟩, ⟨279, true, (300341/1000000)⟩, ⟨248, true, (17911/40000)⟩, ⟨346, true, (70989/250000)⟩, ⟨379, false, (22209/125000)⟩, ⟨279, true, (273727/1000000)⟩, ⟨234, true, (81949/200000)⟩, ⟨128, true, (74441/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 152, [0, 27, 20, 34, 9, 1, 35], ⟨268, false, (24857/125000)⟩⟩, ⟨.polynomial 152, [21, 35, 10, 2, 20, 36, 28], ⟨128, true, (5093/8000)⟩⟩, ⟨.polynomial 152, [22, 36, 11, 3, 21, 37, 2], ⟨679, true, (71219/500000)⟩⟩, ⟨.polynomial 153, [35, 30, 39, 20, 6, 38, 25], ⟨379, false, (88373/500000)⟩⟩, ⟨.polynomial 154, [7, 38, 32, 21, 41, 1, 0], ⟨468, true, (322219/1000000)⟩⟩, ⟨.polynomial 155, [36, 32, 27, 39, 14, 22, 40], ⟨468, false, (21909/62500)⟩⟩, ⟨.polynomial 155, [28, 40, 15, 23, 1, 41, 33], ⟨148, true, (709977/1000000)⟩⟩, ⟨.polynomial 156, [40, 5, 0], ⟨248, true, (239033/500000)⟩⟩]
def state41 : List Endpoint := [⟨248, true, (239033/500000)⟩, ⟨148, true, (709977/1000000)⟩, ⟨468, false, (21909/62500)⟩, ⟨468, true, (322219/1000000)⟩, ⟨379, false, (88373/500000)⟩, ⟨679, true, (71219/500000)⟩, ⟨128, true, (5093/8000)⟩, ⟨268, false, (24857/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨248, true, (239033/500000)⟩, ⟨468, false, (21909/62500)⟩, ⟨268, false, (24857/125000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 2, 7, 46] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 157, [0, 2, 1], ⟨246, false, (35667/500000)⟩⟩]
def state42 : List Endpoint := [⟨246, false, (35667/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  exact false_of_endpoints (index := areaIndex (2,4,6))
    (l := 4) (u := 0) (low := (93/1000)) (high := (35667/500000))
    hstate42 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmppmmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR hQRS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmmpmpmm
