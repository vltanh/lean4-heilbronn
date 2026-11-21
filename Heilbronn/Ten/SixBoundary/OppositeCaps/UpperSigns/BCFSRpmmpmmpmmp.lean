module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmpmm

/-! The scalar contradiction of the BC/FS route Rpmmpmmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmp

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (7,3,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((9950558372041/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-71185069179/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((16784474101389/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2246182273/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3805483/157502500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((105631167527/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-20497961239/980468750000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1567333942503/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((218596129873/3137500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10402638485029/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,3,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (5337138917483/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (6067676911569/25100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1226671877643/7843750000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (16756961286813/50200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (588676973/1250000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (7112140767709/25100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (10430454107/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((10430454107/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (11817377/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((11817377/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (28277097/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((28277097/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (34447881817167/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((34447881817167/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((1778931/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1635618763/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1635618763/1968781250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52360443409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52360443409/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (5337138917483/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((5337138917483/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (6067676911569/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-6067676911569/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (1226671877643/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-1226671877643/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (21922903/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-21922903/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (16756961286813/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-16756961286813/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (588676973/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-588676973/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (7112140767709/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7112140767709/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,3,4,5,6⟩
def clause : Clause := [[(-1,[349, 569]), (1,[359, 469]), (-1,[369, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 6 5 1 8 9
def clause : Clause := [[(-1,[158, 369]), (1,[189, 356]), (-1,[589, 136]), (-1,[159, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(-1,[15, 479]), (-1,[157, 49]), (1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [[(-1,[156, 479]), (1,[167, 459]), (-1,[567, 149]), (-1,[157, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (-1,[479, 135]), (1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (1,3,4,7,9) true (1846881/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(1,[356, 169]), (-1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 9 3 4 5 8
def clause : Clause := [[(1,[345, 789]), (-1,[458, 379]), (-1,[358, 479]), (-1,[348, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,0,2,4,1⟩
def clause : Clause := [[(-1,[25, 145]), (1,[45, 125]), (-1,[15, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.supportPent (9,1,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 4 0 3 5 1
def clause : Clause := [[(1,[35, 124]), (-1,[135, 24]), (-1,[15, 234]), (-1,[13, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [[(-1,[145, 567]), (-1,[456, 157]), (1,[457, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (-1,[589, 46]), (1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 1 7 0 2 4 5
def clause : Clause := [[(-1,[24, 157]), (-1,[245, 17]), (1,[45, 127]), (-1,[25, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨1,3,5,7,9⟩
def clause : Clause := [[(1,[135, 179]), (-1,[137, 159]), (-1,[139, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(-1,[347, 579]), (-1,[357, 479]), (1,[379, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 1 7 0 4 5 6
def clause : Clause := [[(1,[45, 167]), (-1,[456, 17]), (-1,[56, 147]), (-1,[46, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 6 9 0 3 4 5
def clause : Clause := [[(-1,[34, 569]), (-1,[345, 69]), (-1,[45, 369]), (1,[35, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (-1,[36, 359]), (1,[39, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨3,1,6,7,9⟩
def clause : Clause := [[(-1,[136, 379]), (-1,[137, 369]), (1,[139, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨5,0,4,1,6⟩
def clause : Clause := [[(1,[45, 156]), (-1,[15, 456]), (-1,[56, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨5,0,1,6,7⟩
def clause : Clause := [[(1,[15, 567]), (-1,[56, 157]), (-1,[57, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(1,[135, 169]), (-1,[136, 159]), (-1,[139, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,0,5,1,9⟩
def clause : Clause := [[(-1,[56, 169]), (-1,[16, 569]), (1,[69, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 0 6 3 4 5 9
def clause : Clause := [[(-1,[345, 69]), (-1,[459, 36]), (-1,[359, 46]), (1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (-1,[167, 345]), (1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 3 9 0 4 1 6
def clause : Clause := [[(-1,[14, 369]), (1,[146, 39]), (-1,[16, 349]), (-1,[46, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 3 9 0 5 1 6
def clause : Clause := [[(-1,[15, 369]), (1,[156, 39]), (-1,[16, 359]), (-1,[56, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 3 9 0 1 6 7
def clause : Clause := [[(-1,[16, 379]), (1,[167, 39]), (-1,[67, 139]), (-1,[17, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.1
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.2
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 3 4 7 9 true (33/50) (79/200) (38/125) (1846881/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,3,4) true (33/50) (21922903/50200000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,3,4) true (21922903/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 1 3 4 false
              [(-1,[2, 3]), (1,[2, 5]), (-1,[5])] ((-21922903/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,7) true (79/200) (1226671877643/7843750000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,7) true (1226671877643/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmm.Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-1226671877643/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,7,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 46, 35], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [83, 71, 81, 77, 24], ⟨13, true, (110527/1000000)⟩⟩, ⟨.polynomial 2, [84, 51, 0, 67, 23], ⟨123, true, (54409/500000)⟩⟩, ⟨.polynomial 3, [0, 51, 66, 52, 17], ⟨138, true, (49577/500000)⟩⟩, ⟨.polynomial 4, [53, 46, 51, 50, 8], ⟨356, true, (131867/1000000)⟩⟩, ⟨.polynomial 5, [59, 43, 56, 45, 12], ⟨148, true, (1769/12500)⟩⟩, ⟨.polynomial 6, [82, 43, 74, 61, 11], ⟨45, true, (242017/1000000)⟩⟩, ⟨.polynomial 7, [83, 41, 76, 56, 24], ⟨357, true, (172429/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (172429/1000000)⟩, ⟨45, true, (242017/1000000)⟩, ⟨148, true, (1769/12500)⟩, ⟨356, true, (131867/1000000)⟩, ⟨138, true, (49577/500000)⟩, ⟨123, true, (54409/500000)⟩, ⟨13, true, (110527/1000000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 40, 57, 45, 11], ⟨359, true, (364133/1000000)⟩⟩, ⟨.polynomial 9, [89, 58, 79, 6, 18], ⟨13, true, (114233/1000000)⟩⟩, ⟨.polynomial 10, [64, 42, 55, 50, 16], ⟨149, true, (67573/500000)⟩⟩, ⟨.polynomial 11, [61, 40, 53, 48, 16], ⟨469, true, (124029/1000000)⟩⟩, ⟨.polynomial 12, [67, 79, 52, 85, 66, 80, 18], ⟨49, true, (9637/40000)⟩⟩, ⟨.polynomial 13, [59, 70, 55, 72, 58, 71, 27], ⟨169, true, (1721/15625)⟩⟩, ⟨.polynomial 14, [53, 70, 41, 75, 50, 73, 16], ⟨127, true, (44333/250000)⟩⟩, ⟨.polynomial 15, [64, 94, 85, 79, 5, 73, 36], ⟨126, true, (721/6250)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (721/6250)⟩, ⟨127, true, (44333/250000)⟩, ⟨169, true, (1721/15625)⟩, ⟨49, true, (9637/40000)⟩, ⟨469, true, (124029/1000000)⟩, ⟨149, true, (67573/500000)⟩, ⟨13, true, (114233/1000000)⟩, ⟨359, true, (364133/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 95, 84, 76, 3, 74, 35], ⟨269, true, (107681/1000000)⟩⟩, ⟨.polynomial 17, [10, 62, 54, 7, 85, 71, 23], ⟨49, true, (25241/100000)⟩⟩, ⟨.polynomial 18, [51, 60, 44, 64, 50, 61, 17], ⟨189, true, (120007/1000000)⟩⟩, ⟨.polynomial 19, [81, 61, 77, 69, 79, 10, 32], ⟨456, true, (13661/125000)⟩⟩, ⟨.polynomial 20, [69, 92, 90, 73, 10, 0, 41], ⟨146, true, (117483/1000000)⟩⟩, ⟨.polynomial 21, [70, 57, 53, 73, 66, 60, 26], ⟨147, true, (4359/31250)⟩⟩, ⟨.polynomial 22, [92, 58, 56, 4, 91, 11, 24], ⟨17, true, (26333/200000)⟩⟩, ⟨.polynomial 23, [58, 59, 54, 12, 57, 11, 25], ⟨167, true, (53153/500000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (53153/500000)⟩, ⟨17, true, (26333/200000)⟩, ⟨147, true, (4359/31250)⟩, ⟨146, true, (117483/1000000)⟩, ⟨456, true, (13661/125000)⟩, ⟨189, true, (120007/1000000)⟩, ⟨49, true, (25241/100000)⟩, ⟨269, true, (107681/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [76, 56, 60, 73, 74, 58, 27], ⟨379, true, (22539/125000)⟩⟩, ⟨.polynomial 25, [106, 54, 7, 83, 103, 5, 35], ⟨56, true, (127187/1000000)⟩⟩, ⟨.polynomial 26, [107, 60, 87, 95, 106, 65, 44], ⟨257, true, (104109/1000000)⟩⟩, ⟨.polynomial 27, [76, 51, 59, 68, 72, 55, 32], ⟨178, true, (131659/1000000)⟩⟩, ⟨.polynomial 28, [104, 53, 98, 3, 18, 55, 34], ⟨79, true, (31429/250000)⟩⟩, ⟨.polynomial 29, [91, 54, 88, 65, 90, 56, 32], ⟨279, true, (11183/62500)⟩⟩, ⟨.polynomial 30, [85, 55, 79, 66, 84, 57, 33], ⟨379, true, (207073/1000000)⟩⟩, ⟨.polynomial 31, [100, 8, 65], ⟨15, true, (63533/200000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (63533/200000)⟩, ⟨379, true, (207073/1000000)⟩, ⟨279, true, (11183/62500)⟩, ⟨79, true, (31429/250000)⟩, ⟨178, true, (131659/1000000)⟩, ⟨257, true, (104109/1000000)⟩, ⟨56, true, (127187/1000000)⟩, ⟨379, true, (22539/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨15, true, (63533/200000)⟩, ⟨379, true, (207073/1000000)⟩, ⟨279, true, (11183/62500)⟩, ⟨79, true, (31429/250000)⟩, ⟨178, true, (131659/1000000)⟩, ⟨257, true, (104109/1000000)⟩, ⟨56, true, (127187/1000000)⟩, ⟨167, true, (53153/500000)⟩, ⟨17, true, (26333/200000)⟩, ⟨147, true, (4359/31250)⟩, ⟨146, true, (117483/1000000)⟩, ⟨456, true, (13661/125000)⟩, ⟨189, true, (120007/1000000)⟩, ⟨269, true, (107681/1000000)⟩, ⟨126, true, (721/6250)⟩, ⟨127, true, (44333/250000)⟩, ⟨169, true, (1721/15625)⟩, ⟨357, true, (172429/1000000)⟩, ⟨148, true, (1769/12500)⟩, ⟨356, true, (131867/1000000)⟩, ⟨138, true, (49577/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨139, false, (34447881817167/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (588676973/1250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (7112140767709/25100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 24, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 62, 64, 66, 68, 69, 70, 71, 74, 76, 78, 80, 81, 83, 85, 86, 87, 88, 90, 92, 93, 95, 96, 98, 99, 101, 103, 104, 106, 107, 108, 109, 112, 113, 114] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [6, 69, 47], ⟨58, true, (313187/1000000)⟩⟩, ⟨.polynomial 33, [72, 4, 46], ⟨59, true, (77929/250000)⟩⟩, ⟨.polynomial 34, [70, 66, 21], ⟨235, true, (317867/1000000)⟩⟩, ⟨.polynomial 35, [68, 67, 14], ⟨245, true, (36911/125000)⟩⟩, ⟨.polynomial 36, [9, 19, 53], ⟨125, true, (374441/1000000)⟩⟩, ⟨.polynomial 37, [10, 7, 50], ⟨259, true, (376037/1000000)⟩⟩, ⟨.polynomial 38, [23, 7, 51], ⟨359, true, (236251/500000)⟩⟩, ⟨.polynomial 39, [63, 62, 14], ⟨137, true, (146153/500000)⟩⟩]
def state4 : List Endpoint := [⟨137, true, (146153/500000)⟩, ⟨359, true, (236251/500000)⟩, ⟨259, true, (376037/1000000)⟩, ⟨125, true, (374441/1000000)⟩, ⟨245, true, (36911/125000)⟩, ⟨235, true, (317867/1000000)⟩, ⟨59, true, (77929/250000)⟩, ⟨58, true, (313187/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [64, 62, 24], ⟨139, true, (18509/62500)⟩⟩, ⟨.polynomial 41, [62, 18, 58], ⟨145, true, (20343/62500)⟩⟩, ⟨.polynomial 42, [59, 56, 14], ⟨158, true, (317659/1000000)⟩⟩, ⟨.polynomial 43, [9, 32], ⟨69, true, (131949/1000000)⟩⟩, ⟨.polynomial 44, [12], ⟨13, true, (63533/200000)⟩⟩, ⟨.polynomial 45, [3], ⟨134, false, (42157/62500)⟩⟩, ⟨.polynomial 46, [72], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 47, [], ⟨159, false, (249/1000)⟩⟩]
def state5 : List Endpoint := [⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (42157/62500)⟩, ⟨13, true, (63533/200000)⟩, ⟨69, true, (131949/1000000)⟩, ⟨158, true, (317659/1000000)⟩, ⟨145, true, (20343/62500)⟩, ⟨139, true, (18509/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [59, 77, 90, 92, 17, 75, 7], ⟨156, true, (3609/10000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [60, 78, 91, 93, 89, 35, 71], ⟨567, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [61, 79, 92, 94, 27, 11, 28], ⟨167, true, (4707/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 39, 26, 95, 92, 79, 72], ⟨468, true, (120983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [61, 75, 9, 96, 20, 78, 65], ⟨568, true, (34613/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [59, 71, 30, 93, 101, 18, 88], ⟨247, true, (19331/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [60, 72, 31, 94, 100, 85, 84], ⟨347, true, (47541/250000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (47541/250000)⟩, ⟨247, true, (19331/62500)⟩, ⟨568, true, (34613/250000)⟩, ⟨468, true, (120983/1000000)⟩, ⟨167, true, (4707/31250)⟩, ⟨567, true, (101939/1000000)⟩, ⟨156, true, (3609/10000)⟩, ⟨19, false, (249/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [61, 73, 32, 95, 11, 51], ⟨137, false, (146179/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,9, false⟩, [62, 74, 33, 96, 8, 9], ⟨179, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 4, 95, 32, 106, 23, 93], ⟨236, true, (116859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [60, 81, 40, 0, 4, 3, 77], ⟨467, true, (133609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 38, 42, 93, 95, 87, 48], ⟨368, true, (23413/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 39, 85, 89, 109, 108, 107], ⟨26, true, (23729/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [16, 40, 86, 90, 31, 80, 73], ⟨679, true, (28217/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [58, 13, 87, 50, 58], ⟨356, false, (84519/200000)⟩⟩]
def state7 : List Endpoint := [⟨356, false, (84519/200000)⟩, ⟨679, true, (28217/250000)⟩, ⟨26, true, (23729/200000)⟩, ⟨368, true, (23413/250000)⟩, ⟨467, true, (133609/1000000)⟩, ⟨236, true, (116859/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨137, false, (146179/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 1,9, true⟩, [59, 14, 88, 51, 23, 80], ⟨169, true, (65903/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 78, 34, 50, 20, 33, 103], ⟨17, true, (182531/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 14, 89, 90, 95, 10], ⟨346, true, (19941/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [10, 15, 90, 91, 21, 44], ⟨146, false, (218881/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [61, 3, 90, 92, 94, 29], ⟨356, true, (158091/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [62, 4, 91, 93, 99, 27, 88], ⟨456, true, (171953/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [63, 5, 92, 94, 95, 27, 82], ⟨568, true, (29731/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 88, 48, 92, 116, 115, 26], ⟨37, true, (350013/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (350013/1000000)⟩, ⟨568, true, (29731/200000)⟩, ⟨456, true, (171953/1000000)⟩, ⟨356, true, (158091/1000000)⟩, ⟨146, false, (218881/500000)⟩, ⟨346, true, (19941/200000)⟩, ⟨17, true, (182531/1000000)⟩, ⟨169, true, (65903/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, true, (350013/1000000)⟩, ⟨568, true, (29731/200000)⟩, ⟨456, true, (171953/1000000)⟩, ⟨356, true, (158091/1000000)⟩, ⟨146, false, (218881/500000)⟩, ⟨346, true, (19941/200000)⟩, ⟨17, true, (182531/1000000)⟩, ⟨169, true, (65903/500000)⟩, ⟨356, false, (84519/200000)⟩, ⟨679, true, (28217/250000)⟩, ⟨26, true, (23729/200000)⟩, ⟨368, true, (23413/250000)⟩, ⟨467, true, (133609/1000000)⟩, ⟨236, true, (116859/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨137, false, (146179/250000)⟩, ⟨347, true, (47541/250000)⟩, ⟨468, true, (120983/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨156, true, (3609/10000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (42157/62500)⟩, ⟨13, true, (63533/200000)⟩, ⟨158, true, (317659/1000000)⟩, ⟨145, true, (20343/62500)⟩, ⟨139, true, (18509/62500)⟩, ⟨359, true, (236251/500000)⟩, ⟨259, true, (376037/1000000)⟩, ⟨125, true, (374441/1000000)⟩, ⟨59, true, (77929/250000)⟩, ⟨379, true, (207073/1000000)⟩, ⟨257, true, (104109/1000000)⟩, ⟨56, true, (127187/1000000)⟩, ⟨146, true, (117483/1000000)⟩, ⟨189, true, (120007/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨148, true, (1769/12500)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (588676973/1250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 38, 41, 45, 46, 50, 52, 57, 58, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 111, 113, 114, 116, 118, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [39, 58, 62, 65, 76, 29, 73], ⟨127, true, (13953/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [40, 59, 63, 66, 72, 70, 27], ⟨137, true, (402499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [41, 60, 64, 67, 7, 5, 68], ⟨367, true, (107181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [42, 61, 65, 68, 37, 22, 10], ⟨167, true, (84197/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [43, 62, 66, 69, 41, 28, 39], ⟨178, true, (81649/500000)⟩⟩, ⟨.polynomial 49, [20, 19], ⟨139, false, (661313/1000000)⟩⟩, ⟨.polynomial 50, [16, 86, 81], ⟨24, true, (60929/200000)⟩⟩, ⟨.polynomial 51, [87, 85, 24], ⟨48, true, (306983/1000000)⟩⟩]
def state9 : List Endpoint := [⟨48, true, (306983/1000000)⟩, ⟨24, true, (60929/200000)⟩, ⟨139, false, (661313/1000000)⟩, ⟨178, true, (81649/500000)⟩, ⟨167, true, (84197/500000)⟩, ⟨367, true, (107181/1000000)⟩, ⟨137, true, (402499/1000000)⟩, ⟨127, true, (13953/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [87, 14, 69], ⟨15, true, (368531/1000000)⟩⟩, ⟨.polynomial 53, [42, 87, 10], ⟨58, true, (184421/500000)⟩⟩, ⟨.polynomial 54, [23, 84, 13], ⟨235, true, (7359/20000)⟩⟩, ⟨.polynomial 55, [86, 85, 13], ⟨245, true, (357953/1000000)⟩⟩, ⟨.polynomial 56, [44, 11, 73], ⟨125, true, (420357/1000000)⟩⟩, ⟨.polynomial 57, [80, 79, 20], ⟨139, true, (158903/500000)⟩⟩, ⟨.polynomial 58, [75, 32, 10], ⟨156, true, (363333/1000000)⟩⟩, ⟨.polynomial 59, [76, 74, 10], ⟨158, true, (174649/500000)⟩⟩]
def state10 : List Endpoint := [⟨158, true, (174649/500000)⟩, ⟨156, true, (363333/1000000)⟩, ⟨139, true, (158903/500000)⟩, ⟨125, true, (420357/1000000)⟩, ⟨245, true, (357953/1000000)⟩, ⟨235, true, (7359/20000)⟩, ⟨58, true, (184421/500000)⟩, ⟨15, true, (368531/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [34, 74, 25], ⟨569, true, (307807/1000000)⟩⟩, ⟨.polynomial 2, [101, 86, 40, 6, 72], ⟨123, true, (206991/1000000)⟩⟩, ⟨.polynomial 61, [73, 40, 41, 90, 87], ⟨34, false, (15907/20000)⟩⟩, ⟨.polynomial 62, [42, 16, 19, 86, 34], ⟨36, true, (113899/1000000)⟩⟩, ⟨.polynomial 3, [2, 88, 97, 89, 68], ⟨138, true, (111279/1000000)⟩⟩, ⟨.polynomial 63, [93, 0, 91, 90, 43], ⟨358, true, (58031/500000)⟩⟩, ⟨.polynomial 64, [93, 19, 38, 89, 37], ⟨346, true, (13787/125000)⟩⟩, ⟨.polynomial 4, [92, 89, 50, 90, 17], ⟨356, true, (41011/250000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (41011/250000)⟩, ⟨346, true, (13787/125000)⟩, ⟨358, true, (58031/500000)⟩, ⟨138, true, (111279/1000000)⟩, ⟨36, true, (113899/1000000)⟩, ⟨34, false, (15907/20000)⟩, ⟨123, true, (206991/1000000)⟩, ⟨569, true, (307807/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [2, 90, 51, 35, 32], ⟨389, true, (130253/1000000)⟩⟩, ⟨.polynomial 5, [96, 89, 95, 50, 46], ⟨148, true, (7239/31250)⟩⟩, ⟨.polynomial 66, [108, 51, 17, 98, 68], ⟨45, true, (248623/1000000)⟩⟩, ⟨.polynomial 67, [106, 11, 17, 88, 78], ⟨578, true, (50597/500000)⟩⟩, ⟨.polynomial 68, [97, 92, 6, 53, 66], ⟨345, true, (123603/1000000)⟩⟩, ⟨.polynomial 69, [52, 90, 20, 27, 71], ⟨17, true, (10147/50000)⟩⟩, ⟨.polynomial 70, [97, 13, 96, 15, 38], ⟨169, true, (147697/1000000)⟩⟩, ⟨.polynomial 71, [2, 1, 56, 31, 102, 110, 73], ⟨47, true, (204933/1000000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (204933/1000000)⟩, ⟨169, true, (147697/1000000)⟩, ⟨17, true, (10147/50000)⟩, ⟨345, true, (123603/1000000)⟩, ⟨578, true, (50597/500000)⟩, ⟨45, true, (248623/1000000)⟩, ⟨148, true, (7239/31250)⟩, ⟨389, true, (130253/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [5, 99, 34, 55, 112, 101, 54], ⟨56, true, (52737/250000)⟩⟩, ⟨.polynomial 73, [113, 31, 45, 56, 1, 100, 55], ⟨67, true, (5867/40000)⟩⟩, ⟨.polynomial 74, [1, 20, 17, 57, 64, 101, 76], ⟨69, true, (221119/1000000)⟩⟩, ⟨.polynomial 75, [109, 21, 18, 17, 63, 102, 77], ⟨269, true, (14631/100000)⟩⟩, ⟨.polynomial 18, [20, 102, 93, 103, 96, 47, 44], ⟨189, true, (79439/500000)⟩⟩, ⟨.polynomial 76, [24, 117, 28, 112, 120, 39, 41], ⟨25, true, (1633/8000)⟩⟩, ⟨.polynomial 20, [107, 118, 29, 15, 61, 40, 93], ⟨146, true, (45583/250000)⟩⟩, ⟨.polynomial 21, [108, 101, 99, 55, 25, 104, 80], ⟨147, true, (37113/250000)⟩⟩]
def state13 : List Endpoint := [⟨147, true, (37113/250000)⟩, ⟨146, true, (45583/250000)⟩, ⟨25, true, (1633/8000)⟩, ⟨189, true, (79439/500000)⟩, ⟨269, true, (14631/100000)⟩, ⟨69, true, (221119/1000000)⟩, ⟨67, true, (5867/40000)⟩, ⟨56, true, (52737/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨147, true, (37113/250000)⟩, ⟨146, true, (45583/250000)⟩, ⟨25, true, (1633/8000)⟩, ⟨189, true, (79439/500000)⟩, ⟨269, true, (14631/100000)⟩, ⟨69, true, (221119/1000000)⟩, ⟨67, true, (5867/40000)⟩, ⟨56, true, (52737/250000)⟩, ⟨169, true, (147697/1000000)⟩, ⟨17, true, (10147/50000)⟩, ⟨345, true, (123603/1000000)⟩, ⟨578, true, (50597/500000)⟩, ⟨148, true, (7239/31250)⟩, ⟨389, true, (130253/1000000)⟩, ⟨356, true, (41011/250000)⟩, ⟨346, true, (13787/125000)⟩, ⟨358, true, (58031/500000)⟩, ⟨36, true, (113899/1000000)⟩, ⟨34, false, (15907/20000)⟩, ⟨569, true, (307807/1000000)⟩, ⟨125, true, (420357/1000000)⟩, ⟨245, true, (357953/1000000)⟩, ⟨15, true, (368531/1000000)⟩, ⟨48, true, (306983/1000000)⟩, ⟨24, true, (60929/200000)⟩, ⟨367, true, (107181/1000000)⟩, ⟨137, true, (402499/1000000)⟩, ⟨127, true, (13953/62500)⟩, ⟨568, true, (29731/200000)⟩, ⟨236, true, (116859/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨137, false, (146179/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (63533/200000)⟩, ⟨145, true, (20343/62500)⟩, ⟨379, true, (207073/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (588676973/1250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 27, 28, 31, 32, 33, 37, 38, 39, 41, 53, 54, 55, 60, 61, 63, 65, 71, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [24, 59, 72, 75, 79, 63, 52], ⟨257, true, (107277/1000000)⟩⟩, ⟨.polynomial 77, [63, 27, 17, 1, 68, 60, 34], ⟨178, true, (103449/500000)⟩⟩, ⟨.polynomial 78, [12, 10, 37, 66, 70, 21, 44], ⟨469, true, (26091/125000)⟩⟩, ⟨.polynomial 28, [81, 59, 25, 39, 37, 60, 45], ⟨79, true, (44243/250000)⟩⟩, ⟨.polynomial 29, [25, 60, 24, 64, 76, 61, 44], ⟨279, true, (206253/1000000)⟩⟩, ⟨.polynomial 30, [15, 61, 71, 65, 73, 62, 45], ⟨379, true, (207089/1000000)⟩⟩, ⟨.polynomial 79, [68, 0, 22, 66, 73, 63, 39], ⟨789, true, (126477/1000000)⟩⟩, ⟨.polynomial 80, [24, 83, 22], ⟨34, true, (63439/200000)⟩⟩]
def state14 : List Endpoint := [⟨34, true, (63439/200000)⟩, ⟨789, true, (126477/1000000)⟩, ⟨379, true, (207089/1000000)⟩, ⟨279, true, (206253/1000000)⟩, ⟨79, true, (44243/250000)⟩, ⟨469, true, (26091/125000)⟩, ⟨178, true, (103449/500000)⟩, ⟨257, true, (107277/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [25, 14, 33], ⟨37, true, (73551/200000)⟩⟩, ⟨.polynomial 31, [84, 18, 68], ⟨15, true, (19447/50000)⟩⟩, ⟨.polynomial 32, [17, 84, 38], ⟨58, true, (452603/1000000)⟩⟩, ⟨.polynomial 33, [86, 7, 68], ⟨59, true, (90743/250000)⟩⟩, ⟨.polynomial 34, [41, 82, 26], ⟨235, true, (373903/1000000)⟩⟩, ⟨.polynomial 36, [12, 40, 72], ⟨125, true, (16941/40000)⟩⟩, ⟨.polynomial 37, [13, 9, 71], ⟨259, true, (40653/100000)⟩⟩, ⟨.polynomial 38, [52, 9, 72], ⟨359, true, (236259/500000)⟩⟩]
def state15 : List Endpoint := [⟨359, true, (236259/500000)⟩, ⟨259, true, (40653/100000)⟩, ⟨125, true, (16941/40000)⟩, ⟨235, true, (373903/1000000)⟩, ⟨59, true, (90743/250000)⟩, ⟨58, true, (452603/1000000)⟩, ⟨15, true, (19447/50000)⟩, ⟨37, true, (73551/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [81, 80, 24], ⟨139, true, (333697/1000000)⟩⟩, ⟨.polynomial 82, [48, 11, 47], ⟨139, false, (591541/1000000)⟩⟩, ⟨.polynomial 41, [81, 18, 77], ⟨145, true, (83613/250000)⟩⟩, ⟨.polynomial 42, [78, 30, 17], ⟨158, true, (100273/250000)⟩⟩, ⟨.polynomial 83, [31, 77, 13], ⟨589, true, (320671/1000000)⟩⟩, ⟨.polynomial 44, [11], ⟨13, true, (19447/50000)⟩⟩, ⟨.polynomial 45, [3], ⟨134, false, (166387/250000)⟩⟩, ⟨.polynomial 46, [33], ⟨135, false, (876397/1000000)⟩⟩]
def state16 : List Endpoint := [⟨135, false, (876397/1000000)⟩, ⟨134, false, (166387/250000)⟩, ⟨13, true, (19447/50000)⟩, ⟨589, true, (320671/1000000)⟩, ⟨158, true, (100273/250000)⟩, ⟨145, true, (83613/250000)⟩, ⟨139, false, (591541/1000000)⟩, ⟨139, true, (333697/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [42, 39, 100, 41, 14, 90, 5], ⟨156, true, (7681/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [43, 40, 101, 42, 100, 62, 88], ⟨567, true, (102287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [44, 41, 102, 43, 35, 52, 26], ⟨167, true, (185713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 41, 34, 44, 50, 94, 89], ⟨468, true, (16631/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [82, 92, 33, 45, 17, 44, 7], ⟨568, true, (181761/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [80, 88, 38, 104, 53, 50, 101], ⟨247, true, (344469/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [81, 89, 39, 105, 22, 40, 98], ⟨347, true, (97501/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [82, 90, 40, 106, 9, 7], ⟨137, false, (574603/1000000)⟩⟩]
def state17 : List Endpoint := [⟨137, false, (574603/1000000)⟩, ⟨347, true, (97501/500000)⟩, ⟨247, true, (344469/1000000)⟩, ⟨568, true, (181761/1000000)⟩, ⟨468, true, (16631/125000)⟩, ⟨167, true, (185713/1000000)⟩, ⟨567, true, (102287/1000000)⟩, ⟨156, true, (7681/20000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [83, 91, 41, 107, 21, 12], ⟨578, true, (24059/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [83, 4, 107, 40, 113, 20, 106], ⟨236, true, (24561/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [81, 98, 38, 0, 4, 3, 94], ⟨467, true, (71939/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [80, 32, 39, 106, 108, 102, 48], ⟨368, true, (12119/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 37, 101, 51, 116, 60, 115], ⟨26, true, (61287/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [14, 38, 102, 52, 31, 97, 93], ⟨679, true, (24851/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [14, 13, 103, 52, 14], ⟨356, false, (399347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 1,9, true⟩, [15, 14, 104, 53, 22, 97], ⟨169, true, (156099/1000000)⟩⟩]
def state18 : List Endpoint := [⟨169, true, (156099/1000000)⟩, ⟨356, false, (399347/1000000)⟩, ⟨679, true, (24851/200000)⟩, ⟨26, true, (61287/500000)⟩, ⟨368, true, (12119/125000)⟩, ⟨467, true, (71939/500000)⟩, ⟨236, true, (24561/200000)⟩, ⟨578, true, (24059/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨169, true, (156099/1000000)⟩, ⟨356, false, (399347/1000000)⟩, ⟨679, true, (24851/200000)⟩, ⟨26, true, (61287/500000)⟩, ⟨368, true, (12119/125000)⟩, ⟨467, true, (71939/500000)⟩, ⟨236, true, (24561/200000)⟩, ⟨578, true, (24059/200000)⟩, ⟨137, false, (574603/1000000)⟩, ⟨347, true, (97501/500000)⟩, ⟨468, true, (16631/125000)⟩, ⟨167, true, (185713/1000000)⟩, ⟨567, true, (102287/1000000)⟩, ⟨156, true, (7681/20000)⟩, ⟨135, false, (876397/1000000)⟩, ⟨134, false, (166387/250000)⟩, ⟨13, true, (19447/50000)⟩, ⟨589, true, (320671/1000000)⟩, ⟨158, true, (100273/250000)⟩, ⟨145, true, (83613/250000)⟩, ⟨139, false, (591541/1000000)⟩, ⟨139, true, (333697/1000000)⟩, ⟨359, true, (236259/500000)⟩, ⟨259, true, (40653/100000)⟩, ⟨125, true, (16941/40000)⟩, ⟨59, true, (90743/250000)⟩, ⟨15, true, (19447/50000)⟩, ⟨37, true, (73551/200000)⟩, ⟨789, true, (126477/1000000)⟩, ⟨379, true, (207089/1000000)⟩, ⟨257, true, (107277/1000000)⟩, ⟨147, true, (37113/250000)⟩, ⟨146, true, (45583/250000)⟩, ⟨25, true, (1633/8000)⟩, ⟨189, true, (79439/500000)⟩, ⟨67, true, (5867/40000)⟩, ⟨56, true, (52737/250000)⟩, ⟨345, true, (123603/1000000)⟩, ⟨148, true, (7239/31250)⟩, ⟨358, true, (58031/500000)⟩, ⟨367, true, (107181/1000000)⟩, ⟨137, true, (402499/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (588676973/1250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 33, 34, 39, 40, 41, 42, 43, 46, 47, 50, 52, 56, 65, 66, 70, 72, 73, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [14, 66, 41, 45, 16, 26], ⟨17, true, (219899/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [9, 12, 41, 73, 17, 28], ⟨36, true, (13207/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 13, 42, 74, 77, 11], ⟨346, true, (113021/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [11, 14, 43, 75, 18, 34], ⟨146, false, (409657/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [24, 4, 75, 76, 77, 26], ⟨356, true, (36679/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [25, 5, 76, 77, 42, 24, 73], ⟨456, true, (90591/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [26, 6, 77, 78, 45, 24, 23], ⟨568, true, (193041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [54, 71, 74, 77, 86, 31, 83], ⟨127, true, (14559/62500)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (14559/62500)⟩, ⟨568, true, (193041/1000000)⟩, ⟨456, true, (90591/500000)⟩, ⟨356, true, (36679/200000)⟩, ⟨146, false, (409657/1000000)⟩, ⟨346, true, (113021/1000000)⟩, ⟨36, true, (13207/100000)⟩, ⟨17, true, (219899/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [55, 72, 75, 78, 83, 81, 29], ⟨137, true, (6644/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [56, 73, 76, 79, 6, 4, 80], ⟨367, true, (11481/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [57, 74, 77, 80, 42, 23, 10], ⟨167, true, (51577/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [58, 75, 78, 81, 49, 29, 45], ⟨178, true, (221097/1000000)⟩⟩, ⟨.polynomial 50, [15, 95, 90], ⟨24, true, (154287/500000)⟩⟩, ⟨.polynomial 84, [11, 48, 3], ⟨37, true, (78711/200000)⟩⟩, ⟨.polynomial 51, [97, 95, 24], ⟨48, true, (39881/125000)⟩⟩, ⟨.polynomial 52, [97, 14, 81], ⟨15, true, (405899/1000000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (405899/1000000)⟩, ⟨48, true, (39881/125000)⟩, ⟨37, true, (78711/200000)⟩, ⟨24, true, (154287/500000)⟩, ⟨178, true, (221097/1000000)⟩, ⟨167, true, (51577/250000)⟩, ⟨367, true, (11481/100000)⟩, ⟨137, true, (6644/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [52, 97, 9], ⟨58, true, (496989/1000000)⟩⟩, ⟨.polynomial 54, [23, 94, 12], ⟨235, true, (499/1250)⟩⟩, ⟨.polynomial 55, [96, 95, 12], ⟨245, true, (183591/500000)⟩⟩, ⟨.polynomial 56, [49, 11, 85], ⟨125, true, (433221/1000000)⟩⟩, ⟨.polynomial 57, [92, 91, 20], ⟨139, true, (342099/1000000)⟩⟩, ⟨.polynomial 58, [87, 33, 10], ⟨156, true, (80319/200000)⟩⟩, ⟨.polynomial 59, [88, 29, 10], ⟨158, true, (54299/125000)⟩⟩, ⟨.polynomial 60, [35, 87, 25], ⟨569, true, (159771/500000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (159771/500000)⟩, ⟨158, true, (54299/125000)⟩, ⟨156, true, (80319/200000)⟩, ⟨139, true, (342099/1000000)⟩, ⟨125, true, (433221/1000000)⟩, ⟨245, true, (183591/500000)⟩, ⟨235, true, (499/1250)⟩, ⟨58, true, (496989/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 85, [31, 88, 52], ⟨589, true, (84943/250000)⟩⟩, ⟨.polynomial 2, [112, 98, 41, 7, 87], ⟨123, true, (250779/1000000)⟩⟩, ⟨.polynomial 61, [88, 41, 42, 63, 99], ⟨34, false, (77129/100000)⟩⟩, ⟨.polynomial 86, [43, 66, 111, 100, 89], ⟨138, true, (62569/500000)⟩⟩, ⟨.polynomial 62, [44, 18, 14, 100, 36], ⟨36, true, (14141/100000)⟩⟩, ⟨.polynomial 63, [66, 1, 103, 102, 44], ⟨358, true, (24043/200000)⟩⟩, ⟨.polynomial 64, [105, 20, 39, 102, 38], ⟨346, true, (118819/1000000)⟩⟩, ⟨.polynomial 65, [1, 102, 53, 35, 32], ⟨389, true, (142711/1000000)⟩⟩]
def state22 : List Endpoint := [⟨389, true, (142711/1000000)⟩, ⟨346, true, (118819/1000000)⟩, ⟨358, true, (24043/200000)⟩, ⟨36, true, (14141/100000)⟩, ⟨138, true, (62569/500000)⟩, ⟨34, false, (77129/100000)⟩, ⟨123, true, (250779/1000000)⟩, ⟨589, true, (84943/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨389, true, (142711/1000000)⟩, ⟨346, true, (118819/1000000)⟩, ⟨358, true, (24043/200000)⟩, ⟨36, true, (14141/100000)⟩, ⟨34, false, (77129/100000)⟩, ⟨123, true, (250779/1000000)⟩, ⟨589, true, (84943/250000)⟩, ⟨569, true, (159771/500000)⟩, ⟨158, true, (54299/125000)⟩, ⟨156, true, (80319/200000)⟩, ⟨139, true, (342099/1000000)⟩, ⟨125, true, (433221/1000000)⟩, ⟨245, true, (183591/500000)⟩, ⟨235, true, (499/1250)⟩, ⟨58, true, (496989/1000000)⟩, ⟨15, true, (405899/1000000)⟩, ⟨48, true, (39881/125000)⟩, ⟨37, true, (78711/200000)⟩, ⟨24, true, (154287/500000)⟩, ⟨178, true, (221097/1000000)⟩, ⟨167, true, (51577/250000)⟩, ⟨367, true, (11481/100000)⟩, ⟨137, true, (6644/15625)⟩, ⟨568, true, (193041/1000000)⟩, ⟨456, true, (90591/500000)⟩, ⟨356, true, (36679/200000)⟩, ⟨146, false, (409657/1000000)⟩, ⟨356, false, (399347/1000000)⟩, ⟨26, true, (61287/500000)⟩, ⟨368, true, (12119/125000)⟩, ⟨467, true, (71939/500000)⟩, ⟨236, true, (24561/200000)⟩, ⟨137, false, (574603/1000000)⟩, ⟨347, true, (97501/500000)⟩, ⟨135, false, (876397/1000000)⟩, ⟨134, false, (166387/250000)⟩, ⟨13, true, (19447/50000)⟩, ⟨145, true, (83613/250000)⟩, ⟨259, true, (40653/100000)⟩, ⟨59, true, (90743/250000)⟩, ⟨379, true, (207089/1000000)⟩, ⟨25, true, (1633/8000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (588676973/1250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 33, 35, 36, 37, 38, 40, 41, 46, 47, 48, 51, 55, 57, 61, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [75, 69, 74, 37, 44], ⟨148, true, (234373/1000000)⟩⟩, ⟨.polynomial 87, [42, 38, 16, 13, 52], ⟨45, true, (65393/250000)⟩⟩, ⟨.polynomial 67, [83, 10, 16, 68, 60], ⟨578, true, (65621/500000)⟩⟩, ⟨.polynomial 68, [76, 72, 5, 40, 49], ⟨345, true, (126537/1000000)⟩⟩, ⟨.polynomial 69, [40, 70, 19, 26, 38], ⟨17, true, (238209/1000000)⟩⟩, ⟨.polynomial 88, [10, 71, 16, 27, 39], ⟨127, true, (59201/250000)⟩⟩, ⟨.polynomial 70, [78, 13, 77, 15, 33], ⟨169, true, (83969/500000)⟩⟩, ⟨.polynomial 71, [3, 2, 44, 24, 82, 88, 41], ⟨47, true, (57731/250000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (57731/250000)⟩, ⟨169, true, (83969/500000)⟩, ⟨127, true, (59201/250000)⟩, ⟨17, true, (238209/1000000)⟩, ⟨345, true, (126537/1000000)⟩, ⟨578, true, (65621/500000)⟩, ⟨45, true, (65393/250000)⟩, ⟨148, true, (234373/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [81, 36, 23, 39, 44, 84, 70], ⟨126, true, (195191/1000000)⟩⟩, ⟨.polynomial 89, [27, 81, 86, 45, 91, 14, 44], ⟨26, true, (132509/1000000)⟩⟩, ⟨.polynomial 72, [8, 82, 34, 46, 92, 83, 45], ⟨56, true, (239407/1000000)⟩⟩, ⟨.polynomial 73, [93, 33, 41, 47, 3, 83, 46], ⟨67, true, (87883/500000)⟩⟩, ⟨.polynomial 74, [1, 22, 19, 48, 51, 84, 46], ⟨69, true, (273779/1000000)⟩⟩, ⟨.polynomial 75, [89, 23, 20, 18, 51, 85, 47], ⟨269, true, (170877/1000000)⟩⟩, ⟨.polynomial 18, [22, 85, 20, 86, 79, 43, 41], ⟨189, true, (40573/200000)⟩⟩, ⟨.polynomial 76, [26, 97, 30, 92, 100, 39, 41], ⟨25, true, (57907/250000)⟩⟩]
def state24 : List Endpoint := [⟨25, true, (57907/250000)⟩, ⟨189, true, (40573/200000)⟩, ⟨269, true, (170877/1000000)⟩, ⟨69, true, (273779/1000000)⟩, ⟨67, true, (87883/500000)⟩, ⟨56, true, (239407/1000000)⟩, ⟨26, true, (132509/1000000)⟩, ⟨126, true, (195191/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 20, [89, 98, 31, 17, 52, 40, 78], ⟨146, true, (209059/1000000)⟩⟩, ⟨.polynomial 21, [90, 84, 82, 50, 27, 87, 66], ⟨147, true, (3041/20000)⟩⟩, ⟨.polynomial 26, [36, 84, 96, 99, 103, 88, 77], ⟨257, true, (53881/500000)⟩⟩, ⟨.polynomial 78, [15, 12, 56, 90, 94, 26, 53], ⟨469, true, (109483/500000)⟩⟩, ⟨.polynomial 28, [104, 83, 35, 60, 56, 84, 54], ⟨79, true, (193391/1000000)⟩⟩, ⟨.polynomial 90, [90, 0, 35, 88, 37, 85, 81], ⟨789, true, (136053/1000000)⟩⟩, ⟨.polynomial 29, [34, 85, 33, 89, 100, 86, 70], ⟨279, true, (209901/1000000)⟩⟩, ⟨.polynomial 30, [19, 86, 96, 90, 98, 87, 71], ⟨379, true, (207573/1000000)⟩⟩]
def state25 : List Endpoint := [⟨379, true, (207573/1000000)⟩, ⟨279, true, (209901/1000000)⟩, ⟨789, true, (136053/1000000)⟩, ⟨79, true, (193391/1000000)⟩, ⟨469, true, (109483/500000)⟩, ⟨257, true, (53881/500000)⟩, ⟨147, true, (3041/20000)⟩, ⟨146, true, (209059/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 91, [33, 91, 7, 88, 48, 87, 72], ⟨679, true, (130733/1000000)⟩⟩, ⟨.polynomial 92, [15, 107, 102], ⟨24, true, (318509/1000000)⟩⟩, ⟨.polynomial 80, [29, 108, 27], ⟨34, true, (353229/1000000)⟩⟩, ⟨.polynomial 93, [30, 16, 52], ⟨35, true, (141053/250000)⟩⟩, ⟨.polynomial 81, [31, 16, 49], ⟨37, true, (215993/500000)⟩⟩, ⟨.polynomial 31, [110, 24, 95], ⟨15, true, (424209/1000000)⟩⟩, ⟨.polynomial 32, [19, 110, 53], ⟨58, true, (65681/125000)⟩⟩, ⟨.polynomial 33, [112, 10, 95], ⟨59, true, (379391/1000000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (379391/1000000)⟩, ⟨58, true, (65681/125000)⟩, ⟨15, true, (424209/1000000)⟩, ⟨37, true, (215993/500000)⟩, ⟨35, true, (141053/250000)⟩, ⟨34, true, (353229/1000000)⟩, ⟨24, true, (318509/1000000)⟩, ⟨679, true, (130733/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨59, true, (379391/1000000)⟩, ⟨58, true, (65681/125000)⟩, ⟨15, true, (424209/1000000)⟩, ⟨37, true, (215993/500000)⟩, ⟨35, true, (141053/250000)⟩, ⟨34, true, (353229/1000000)⟩, ⟨24, true, (318509/1000000)⟩, ⟨679, true, (130733/1000000)⟩, ⟨379, true, (207573/1000000)⟩, ⟨279, true, (209901/1000000)⟩, ⟨789, true, (136053/1000000)⟩, ⟨469, true, (109483/500000)⟩, ⟨257, true, (53881/500000)⟩, ⟨147, true, (3041/20000)⟩, ⟨146, true, (209059/1000000)⟩, ⟨25, true, (57907/250000)⟩, ⟨189, true, (40573/200000)⟩, ⟨269, true, (170877/1000000)⟩, ⟨69, true, (273779/1000000)⟩, ⟨67, true, (87883/500000)⟩, ⟨56, true, (239407/1000000)⟩, ⟨26, true, (132509/1000000)⟩, ⟨126, true, (195191/1000000)⟩, ⟨169, true, (83969/500000)⟩, ⟨127, true, (59201/250000)⟩, ⟨17, true, (238209/1000000)⟩, ⟨345, true, (126537/1000000)⟩, ⟨578, true, (65621/500000)⟩, ⟨148, true, (234373/1000000)⟩, ⟨389, true, (142711/1000000)⟩, ⟨346, true, (118819/1000000)⟩, ⟨358, true, (24043/200000)⟩, ⟨36, true, (14141/100000)⟩, ⟨34, false, (77129/100000)⟩, ⟨156, true, (80319/200000)⟩, ⟨245, true, (183591/500000)⟩, ⟨235, true, (499/1250)⟩, ⟨48, true, (39881/125000)⟩, ⟨178, true, (221097/1000000)⟩, ⟨167, true, (51577/250000)⟩, ⟨367, true, (11481/100000)⟩, ⟨137, true, (6644/15625)⟩, ⟨356, true, (36679/200000)⟩, ⟨137, false, (574603/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 41, 44, 45, 48, 51, 52, 53, 54, 57, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 94, [79, 22, 14], ⟨124, true, (1989/4000)⟩⟩, ⟨.polynomial 36, [13, 25, 69], ⟨125, true, (218783/500000)⟩⟩, ⟨.polynomial 37, [14, 11, 68], ⟨259, true, (410663/1000000)⟩⟩, ⟨.polynomial 38, [50, 11, 69], ⟨359, true, (236501/500000)⟩⟩, ⟨.polynomial 40, [78, 77, 27], ⟨139, true, (176969/500000)⟩⟩, ⟨.polynomial 82, [48, 13, 49], ⟨139, false, (36309/62500)⟩⟩, ⟨.polynomial 41, [78, 19, 74], ⟨145, true, (6761/20000)⟩⟩, ⟨.polynomial 42, [75, 34, 45], ⟨158, true, (445339/1000000)⟩⟩]
def state27 : List Endpoint := [⟨158, true, (445339/1000000)⟩, ⟨145, true, (6761/20000)⟩, ⟨139, false, (36309/62500)⟩, ⟨139, true, (176969/500000)⟩, ⟨359, true, (236501/500000)⟩, ⟨259, true, (410663/1000000)⟩, ⟨125, true, (218783/500000)⟩, ⟨124, true, (1989/4000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 83, [35, 74, 18], ⟨589, true, (72059/200000)⟩⟩, ⟨.polynomial 95, [4, 65], ⟨129, true, (46709/500000)⟩⟩, ⟨.polynomial 96, [46, 65], ⟨234, true, (16243/125000)⟩⟩, ⟨.polynomial 44, [13], ⟨13, true, (424209/1000000)⟩⟩, ⟨.polynomial 45, [5], ⟨134, false, (13239/20000)⟩⟩, ⟨.polynomial 46, [39], ⟨135, false, (873463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [47, 44, 97, 46, 96, 61, 86], ⟨567, true, (102577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 57, 35, 47, 52, 91, 86], ⟨468, true, (140297/1000000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (140297/1000000)⟩, ⟨567, true, (102577/1000000)⟩, ⟨135, false, (873463/1000000)⟩, ⟨134, false, (13239/20000)⟩, ⟨13, true, (424209/1000000)⟩, ⟨234, true, (16243/125000)⟩, ⟨129, true, (46709/500000)⟩, ⟨589, true, (72059/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [79, 89, 34, 48, 17, 47, 7], ⟨568, true, (206409/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [77, 85, 42, 99, 23, 52, 16], ⟨247, true, (361263/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [78, 86, 43, 100, 23, 44, 95], ⟨347, true, (202187/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [79, 87, 44, 101, 23, 94], ⟨357, true, (11081/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [80, 88, 45, 102, 8, 6], ⟨137, false, (283763/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [81, 89, 46, 103, 22, 13], ⟨578, true, (68397/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [81, 5, 103, 42, 108, 58, 102], ⟨236, true, (125489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [79, 96, 40, 0, 5, 4, 92], ⟨467, true, (15091/100000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (15091/100000)⟩, ⟨236, true, (125489/1000000)⟩, ⟨578, true, (68397/500000)⟩, ⟨137, false, (283763/500000)⟩, ⟨357, true, (11081/62500)⟩, ⟨347, true, (202187/1000000)⟩, ⟨247, true, (361263/1000000)⟩, ⟨568, true, (206409/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 35, 41, 103, 104, 100, 53], ⟨368, true, (49137/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [11, 59, 99, 67, 11], ⟨356, false, (94717/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 1,9, true⟩, [12, 60, 100, 68, 21, 93], ⟨169, true, (172633/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 95, 68, 7, 15, 29], ⟨17, true, (125839/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [7, 67, 68, 102, 16, 31], ⟨36, true, (78303/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 68, 69, 103, 106, 10], ⟨346, true, (60739/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [9, 69, 70, 104, 17, 43], ⟨146, false, (394649/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [25, 4, 104, 105, 106, 27], ⟨356, true, (93409/500000)⟩⟩]
def state30 : List Endpoint := [⟨356, true, (93409/500000)⟩, ⟨146, false, (394649/1000000)⟩, ⟨346, true, (60739/500000)⟩, ⟨36, true, (78303/500000)⟩, ⟨17, true, (125839/500000)⟩, ⟨169, true, (172633/1000000)⟩, ⟨356, false, (94717/250000)⟩, ⟨368, true, (49137/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨356, true, (93409/500000)⟩, ⟨146, false, (394649/1000000)⟩, ⟨346, true, (60739/500000)⟩, ⟨36, true, (78303/500000)⟩, ⟨17, true, (125839/500000)⟩, ⟨169, true, (172633/1000000)⟩, ⟨356, false, (94717/250000)⟩, ⟨368, true, (49137/500000)⟩, ⟨467, true, (15091/100000)⟩, ⟨236, true, (125489/1000000)⟩, ⟨578, true, (68397/500000)⟩, ⟨137, false, (283763/500000)⟩, ⟨357, true, (11081/62500)⟩, ⟨347, true, (202187/1000000)⟩, ⟨468, true, (140297/1000000)⟩, ⟨567, true, (102577/1000000)⟩, ⟨135, false, (873463/1000000)⟩, ⟨134, false, (13239/20000)⟩, ⟨13, true, (424209/1000000)⟩, ⟨234, true, (16243/125000)⟩, ⟨129, true, (46709/500000)⟩, ⟨589, true, (72059/200000)⟩, ⟨158, true, (445339/1000000)⟩, ⟨145, true, (6761/20000)⟩, ⟨139, false, (36309/62500)⟩, ⟨139, true, (176969/500000)⟩, ⟨259, true, (410663/1000000)⟩, ⟨125, true, (218783/500000)⟩, ⟨124, true, (1989/4000)⟩, ⟨59, true, (379391/1000000)⟩, ⟨24, true, (318509/1000000)⟩, ⟨679, true, (130733/1000000)⟩, ⟨379, true, (207573/1000000)⟩, ⟨789, true, (136053/1000000)⟩, ⟨257, true, (53881/500000)⟩, ⟨146, true, (209059/1000000)⟩, ⟨25, true, (57907/250000)⟩, ⟨189, true, (40573/200000)⟩, ⟨67, true, (87883/500000)⟩, ⟨56, true, (239407/1000000)⟩, ⟨26, true, (132509/1000000)⟩, ⟨345, true, (126537/1000000)⟩, ⟨148, true, (234373/1000000)⟩, ⟨358, true, (24043/200000)⟩, ⟨156, true, (80319/200000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 38, 39, 40, 42, 44, 46, 47, 48, 51, 52, 53, 58, 60, 63, 66, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [24, 5, 72, 73, 41, 23, 69], ⟨456, true, (184803/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [25, 6, 73, 74, 44, 23, 22], ⟨568, true, (42139/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [51, 67, 70, 73, 30, 29, 22], ⟨127, true, (241167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [52, 68, 71, 74, 79, 77, 28], ⟨137, true, (437461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [53, 69, 72, 75, 6, 4, 76], ⟨367, true, (117157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [54, 70, 73, 76, 40, 49, 10], ⟨167, true, (45011/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [55, 71, 74, 77, 48, 28, 43], ⟨178, true, (32123/125000)⟩⟩, ⟨.polynomial 97, [10, 46, 7], ⟨35, true, (582831/1000000)⟩⟩]
def state31 : List Endpoint := [⟨35, true, (582831/1000000)⟩, ⟨178, true, (32123/125000)⟩, ⟨167, true, (45011/200000)⟩, ⟨367, true, (117157/1000000)⟩, ⟨137, true, (437461/1000000)⟩, ⟨127, true, (241167/1000000)⟩, ⟨568, true, (42139/200000)⟩, ⟨456, true, (184803/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 84, [11, 46, 3], ⟨37, true, (449529/1000000)⟩⟩, ⟨.polynomial 51, [91, 89, 23], ⟨48, true, (326297/1000000)⟩⟩, ⟨.polynomial 52, [91, 14, 77], ⟨15, true, (218839/500000)⟩⟩, ⟨.polynomial 53, [50, 91, 9], ⟨58, true, (271551/500000)⟩⟩, ⟨.polynomial 54, [21, 89, 12], ⟨235, true, (405307/1000000)⟩⟩, ⟨.polynomial 55, [91, 90, 12], ⟨245, true, (370803/1000000)⟩⟩, ⟨.polynomial 56, [48, 11, 81], ⟨125, true, (441929/1000000)⟩⟩, ⟨.polynomial 98, [27, 11, 82], ⟨135, true, (707757/1000000)⟩⟩]
def state32 : List Endpoint := [⟨135, true, (707757/1000000)⟩, ⟨125, true, (441929/1000000)⟩, ⟨245, true, (370803/1000000)⟩, ⟨235, true, (405307/1000000)⟩, ⟨58, true, (271551/500000)⟩, ⟨15, true, (218839/500000)⟩, ⟨48, true, (326297/1000000)⟩, ⟨37, true, (449529/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 99, [28, 48, 81], ⟨359, true, (477869/1000000)⟩⟩, ⟨.polynomial 57, [90, 89, 22], ⟨139, true, (358633/1000000)⟩⟩, ⟨.polynomial 58, [85, 33, 12], ⟨156, true, (52579/125000)⟩⟩, ⟨.polynomial 59, [86, 29, 12], ⟨158, true, (243389/500000)⟩⟩, ⟨.polynomial 60, [35, 85, 51], ⟨569, true, (32631/100000)⟩⟩, ⟨.polynomial 85, [31, 86, 54], ⟨589, true, (365847/1000000)⟩⟩, ⟨.polynomial 2, [107, 6, 40, 9, 85], ⟨123, true, (135629/500000)⟩⟩, ⟨.polynomial 61, [86, 40, 41, 64, 7], ⟨34, false, (185981/250000)⟩⟩]
def state33 : List Endpoint := [⟨34, false, (185981/250000)⟩, ⟨123, true, (135629/500000)⟩, ⟨589, true, (365847/1000000)⟩, ⟨569, true, (32631/100000)⟩, ⟨158, true, (243389/500000)⟩, ⟨156, true, (52579/125000)⟩, ⟨139, true, (358633/1000000)⟩, ⟨359, true, (477869/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 86, [42, 67, 107, 8, 87], ⟨138, true, (66639/500000)⟩⟩, ⟨.polynomial 62, [43, 20, 16, 98, 36], ⟨36, true, (32247/200000)⟩⟩, ⟨.polynomial 63, [67, 1, 101, 10, 43], ⟨358, true, (7807/62500)⟩⟩, ⟨.polynomial 64, [103, 22, 40, 100, 38], ⟨346, true, (30821/250000)⟩⟩, ⟨.polynomial 4, [12, 100, 11, 101, 52], ⟨356, true, (949/5000)⟩⟩, ⟨.polynomial 65, [2, 101, 12, 36, 35], ⟨389, true, (30923/200000)⟩⟩, ⟨.polynomial 5, [106, 100, 105, 53, 77], ⟨148, true, (117733/500000)⟩⟩, ⟨.polynomial 87, [67, 54, 20, 17, 84], ⟨45, true, (289601/1000000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (289601/1000000)⟩, ⟨148, true, (117733/500000)⟩, ⟨389, true, (30923/200000)⟩, ⟨356, true, (949/5000)⟩, ⟨346, true, (30821/250000)⟩, ⟨358, true, (7807/62500)⟩, ⟨36, true, (32247/200000)⟩, ⟨138, true, (66639/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨45, true, (289601/1000000)⟩, ⟨148, true, (117733/500000)⟩, ⟨389, true, (30923/200000)⟩, ⟨356, true, (949/5000)⟩, ⟨346, true, (30821/250000)⟩, ⟨358, true, (7807/62500)⟩, ⟨36, true, (32247/200000)⟩, ⟨34, false, (185981/250000)⟩, ⟨123, true, (135629/500000)⟩, ⟨589, true, (365847/1000000)⟩, ⟨569, true, (32631/100000)⟩, ⟨158, true, (243389/500000)⟩, ⟨156, true, (52579/125000)⟩, ⟨139, true, (358633/1000000)⟩, ⟨135, true, (707757/1000000)⟩, ⟨125, true, (441929/1000000)⟩, ⟨245, true, (370803/1000000)⟩, ⟨235, true, (405307/1000000)⟩, ⟨58, true, (271551/500000)⟩, ⟨15, true, (218839/500000)⟩, ⟨48, true, (326297/1000000)⟩, ⟨37, true, (449529/1000000)⟩, ⟨35, true, (582831/1000000)⟩, ⟨178, true, (32123/125000)⟩, ⟨167, true, (45011/200000)⟩, ⟨367, true, (117157/1000000)⟩, ⟨137, true, (437461/1000000)⟩, ⟨568, true, (42139/200000)⟩, ⟨456, true, (184803/1000000)⟩, ⟨146, false, (394649/1000000)⟩, ⟨356, false, (94717/250000)⟩, ⟨368, true, (49137/500000)⟩, ⟨467, true, (15091/100000)⟩, ⟨236, true, (125489/1000000)⟩, ⟨137, false, (283763/500000)⟩, ⟨347, true, (202187/1000000)⟩, ⟨135, false, (873463/1000000)⟩, ⟨134, false, (13239/20000)⟩, ⟨13, true, (424209/1000000)⟩, ⟨234, true, (16243/125000)⟩, ⟨145, true, (6761/20000)⟩, ⟨259, true, (410663/1000000)⟩, ⟨59, true, (379391/1000000)⟩, ⟨24, true, (318509/1000000)⟩, ⟨379, true, (207573/1000000)⟩, ⟨56, true, (239407/1000000)⟩, ⟨26, true, (132509/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨145, false, (28277097/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21922903/50200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 38, 39, 40, 41, 43, 45, 48, 49, 50, 51, 55, 58, 61, 62, 64, 71, 72, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 7, [22, 67, 80, 14, 59], ⟨357, true, (90929/500000)⟩⟩, ⟨.polynomial 67, [81, 12, 19, 68, 60], ⟨578, true, (145121/1000000)⟩⟩, ⟨.polynomial 68, [16, 72, 7, 42, 51], ⟨345, true, (32631/250000)⟩⟩, ⟨.polynomial 69, [41, 70, 22, 29, 39], ⟨17, true, (264371/1000000)⟩⟩, ⟨.polynomial 100, [77, 46, 76, 23, 17, 49, 67], ⟨169, true, (46163/250000)⟩⟩, ⟨.polynomial 71, [2, 1, 45, 26, 80, 85, 41], ⟨47, true, (259981/1000000)⟩⟩, ⟨.polynomial 101, [20, 49, 25, 45, 44, 22, 69], ⟨124, true, (250771/500000)⟩⟩, ⟨.polynomial 15, [21, 53, 26, 40, 45, 83, 70], ⟨126, true, (13417/62500)⟩⟩]
def state35 : List Endpoint := [⟨126, true, (13417/62500)⟩, ⟨124, true, (250771/500000)⟩, ⟨47, true, (259981/1000000)⟩, ⟨169, true, (46163/250000)⟩, ⟨17, true, (264371/1000000)⟩, ⟨345, true, (32631/250000)⟩, ⟨578, true, (145121/1000000)⟩, ⟨357, true, (90929/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 89, [51, 81, 85, 46, 89, 16, 45], ⟨26, true, (142457/1000000)⟩⟩, ⟨.polynomial 72, [9, 82, 37, 47, 90, 23, 46], ⟨56, true, (258553/1000000)⟩⟩, ⟨.polynomial 73, [91, 36, 42, 48, 4, 83, 47], ⟨67, true, (24337/125000)⟩⟩, ⟨.polynomial 74, [1, 24, 21, 49, 53, 84, 47], ⟨69, true, (30503/100000)⟩⟩, ⟨.polynomial 75, [88, 25, 22, 20, 53, 85, 48], ⟨269, true, (91623/500000)⟩⟩, ⟨.polynomial 18, [24, 85, 22, 86, 79, 44, 43], ⟨189, true, (46683/200000)⟩⟩, ⟨.polynomial 76, [29, 95, 33, 91, 97, 42, 43], ⟨25, true, (25083/100000)⟩⟩, ⟨.polynomial 20, [29, 96, 34, 19, 53, 43, 78], ⟨146, true, (226099/1000000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (226099/1000000)⟩, ⟨25, true, (25083/100000)⟩, ⟨189, true, (46683/200000)⟩, ⟨269, true, (91623/500000)⟩, ⟨69, true, (30503/100000)⟩, ⟨67, true, (24337/125000)⟩, ⟨56, true, (258553/1000000)⟩, ⟨26, true, (142457/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 21, [30, 84, 82, 51, 29, 87, 68], ⟨147, true, (156679/1000000)⟩⟩, ⟨.polynomial 26, [60, 84, 10, 97, 100, 88, 77], ⟨257, true, (112769/1000000)⟩⟩, ⟨.polynomial 102, [102, 85, 35, 14, 3, 44, 81], ⟨127, true, (257307/1000000)⟩⟩, ⟨.polynomial 78, [16, 14, 59, 91, 94, 29, 55], ⟨469, true, (226733/1000000)⟩⟩, ⟨.polynomial 28, [42, 84, 39, 64, 58, 85, 56], ⟨79, true, (211233/1000000)⟩⟩, ⟨.polynomial 90, [91, 0, 39, 89, 41, 86, 82], ⟨789, true, (2913/20000)⟩⟩, ⟨.polynomial 30, [19, 86, 36, 90, 97, 87, 73], ⟨379, true, (210503/1000000)⟩⟩, ⟨.polynomial 91, [35, 91, 7, 88, 51, 87, 74], ⟨679, true, (137287/1000000)⟩⟩]
def state37 : List Endpoint := [⟨679, true, (137287/1000000)⟩, ⟨379, true, (210503/1000000)⟩, ⟨789, true, (2913/20000)⟩, ⟨79, true, (211233/1000000)⟩, ⟨469, true, (226733/1000000)⟩, ⟨127, true, (257307/1000000)⟩, ⟨257, true, (112769/1000000)⟩, ⟨147, true, (156679/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨679, true, (137287/1000000)⟩, ⟨379, true, (210503/1000000)⟩, ⟨789, true, (2913/20000)⟩, ⟨79, true, (211233/1000000)⟩, ⟨469, true, (226733/1000000)⟩, ⟨127, true, (257307/1000000)⟩, ⟨257, true, (112769/1000000)⟩, ⟨147, true, (156679/1000000)⟩, ⟨146, true, (226099/1000000)⟩, ⟨189, true, (46683/200000)⟩, ⟨269, true, (91623/500000)⟩, ⟨69, true, (30503/100000)⟩, ⟨67, true, (24337/125000)⟩, ⟨56, true, (258553/1000000)⟩, ⟨26, true, (142457/1000000)⟩, ⟨126, true, (13417/62500)⟩, ⟨169, true, (46163/250000)⟩, ⟨17, true, (264371/1000000)⟩, ⟨345, true, (32631/250000)⟩, ⟨578, true, (145121/1000000)⟩, ⟨357, true, (90929/500000)⟩, ⟨148, true, (117733/500000)⟩, ⟨389, true, (30923/200000)⟩, ⟨356, true, (949/5000)⟩, ⟨346, true, (30821/250000)⟩, ⟨358, true, (7807/62500)⟩, ⟨36, true, (32247/200000)⟩, ⟨34, false, (185981/250000)⟩, ⟨123, true, (135629/500000)⟩, ⟨156, true, (52579/125000)⟩, ⟨245, true, (370803/1000000)⟩, ⟨48, true, (326297/1000000)⟩, ⟨178, true, (32123/125000)⟩, ⟨167, true, (45011/200000)⟩, ⟨367, true, (117157/1000000)⟩, ⟨137, true, (437461/1000000)⟩, ⟨568, true, (42139/200000)⟩, ⟨236, true, (125489/1000000)⟩, ⟨137, false, (283763/500000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨359, false, (189/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 36, 40, 44, 47, 48, 49, 50, 51, 57, 58, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 92, [14, 70, 66], ⟨24, true, (328457/1000000)⟩⟩, ⟨.polynomial 80, [27, 71, 25], ⟨34, true, (377519/1000000)⟩⟩, ⟨.polynomial 93, [28, 15, 25], ⟨35, true, (152397/250000)⟩⟩, ⟨.polynomial 81, [29, 15, 37], ⟨37, true, (7392/15625)⟩⟩, ⟨.polynomial 31, [73, 21, 61], ⟨15, true, (450371/1000000)⟩⟩, ⟨.polynomial 32, [18, 73, 41], ⟨58, true, (70281/125000)⟩⟩, ⟨.polynomial 33, [75, 9, 61], ⟨59, true, (397233/1000000)⟩⟩, ⟨.polynomial 34, [44, 72, 30], ⟨235, true, (408289/1000000)⟩⟩]
def state38 : List Endpoint := [⟨235, true, (408289/1000000)⟩, ⟨59, true, (397233/1000000)⟩, ⟨58, true, (70281/125000)⟩, ⟨15, true, (450371/1000000)⟩, ⟨37, true, (7392/15625)⟩, ⟨35, true, (152397/250000)⟩, ⟨34, true, (377519/1000000)⟩, ⟨24, true, (328457/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 94, [74, 23, 16], ⟨124, true, (533771/1000000)⟩⟩, ⟨.polynomial 36, [15, 14, 66], ⟨125, true, (115769/250000)⟩⟩, ⟨.polynomial 103, [34, 73, 18], ⟨134, true, (442383/1000000)⟩⟩, ⟨.polynomial 104, [31, 46, 68], ⟨135, true, (712319/1000000)⟩⟩, ⟨.polynomial 38, [32, 13, 67], ⟨359, true, (485361/1000000)⟩⟩, ⟨.polynomial 40, [76, 75, 29], ⟨139, true, (92663/250000)⟩⟩, ⟨.polynomial 82, [52, 15, 53], ⟨139, false, (570937/1000000)⟩⟩, ⟨.polynomial 41, [76, 22, 72], ⟨145, true, (342679/1000000)⟩⟩]
def state39 : List Endpoint := [⟨145, true, (342679/1000000)⟩, ⟨139, false, (570937/1000000)⟩, ⟨139, true, (92663/250000)⟩, ⟨359, true, (485361/1000000)⟩, ⟨135, true, (712319/1000000)⟩, ⟨134, true, (442383/1000000)⟩, ⟨125, true, (115769/250000)⟩, ⟨124, true, (533771/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [73, 35, 48], ⟨158, true, (99021/200000)⟩⟩, ⟨.polynomial 83, [36, 72, 19], ⟨589, true, (383771/1000000)⟩⟩, ⟨.polynomial 44, [13], ⟨13, true, (450371/1000000)⟩⟩, ⟨.polynomial 45, [3], ⟨134, false, (657321/1000000)⟩⟩, ⟨.polynomial 45, [9], ⟨145, false, (557617/1000000)⟩⟩, ⟨.polynomial 46, [39], ⟨135, false, (217369/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [49, 46, 92, 48, 91, 42, 83], ⟨567, true, (26027/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 46, 36, 49, 54, 87, 83], ⟨468, true, (143519/1000000)⟩⟩]
def state40 : List Endpoint := [⟨468, true, (143519/1000000)⟩, ⟨567, true, (26027/250000)⟩, ⟨135, false, (217369/250000)⟩, ⟨145, false, (557617/1000000)⟩, ⟨134, false, (657321/1000000)⟩, ⟨13, true, (450371/1000000)⟩, ⟨589, true, (383771/1000000)⟩, ⟨158, true, (99021/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [76, 86, 35, 50, 18, 49, 6], ⟨568, true, (56017/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 82, 42, 94, 24, 55, 16], ⟨247, true, (7487/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [76, 83, 43, 95, 24, 44, 15], ⟨347, true, (26159/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [77, 84, 44, 96, 24, 15], ⟨357, true, (186271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [78, 85, 45, 97, 9, 6], ⟨137, false, (35061/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [79, 86, 46, 98, 23, 12], ⟨578, true, (148993/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 5, 98, 43, 103, 22, 97], ⟨236, true, (126453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [77, 93, 41, 0, 5, 4, 89], ⟨467, true, (39011/250000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (39011/250000)⟩, ⟨236, true, (126453/1000000)⟩, ⟨578, true, (148993/1000000)⟩, ⟨137, false, (35061/62500)⟩, ⟨357, true, (186271/1000000)⟩, ⟨347, true, (26159/125000)⟩, ⟨247, true, (7487/20000)⟩, ⟨568, true, (56017/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [77, 36, 42, 98, 99, 96, 54], ⟨368, true, (99537/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [11, 62, 96, 56, 11], ⟨356, false, (88961/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 1,9, true⟩, [12, 63, 97, 57, 20, 90], ⟨169, true, (9463/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 92, 70, 7, 16, 30], ⟨17, true, (17173/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [14, 93, 71, 8, 64, 26], ⟨127, true, (131001/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 70, 71, 100, 18, 33], ⟨36, true, (172487/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [9, 71, 72, 101, 91, 33, 107], ⟨56, false, (21933/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 72, 73, 102, 28, 12], ⟨346, true, (127083/1000000)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (127083/1000000)⟩, ⟨56, false, (21933/50000)⟩, ⟨36, true, (172487/1000000)⟩, ⟨127, true, (131001/500000)⟩, ⟨17, true, (17173/62500)⟩, ⟨169, true, (9463/50000)⟩, ⟨356, false, (88961/250000)⟩, ⟨368, true, (99537/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨346, true, (127083/1000000)⟩, ⟨56, false, (21933/50000)⟩, ⟨36, true, (172487/1000000)⟩, ⟨127, true, (131001/500000)⟩, ⟨17, true, (17173/62500)⟩, ⟨169, true, (9463/50000)⟩, ⟨356, false, (88961/250000)⟩, ⟨368, true, (99537/1000000)⟩, ⟨467, true, (39011/250000)⟩, ⟨236, true, (126453/1000000)⟩, ⟨578, true, (148993/1000000)⟩, ⟨137, false, (35061/62500)⟩, ⟨357, true, (186271/1000000)⟩, ⟨347, true, (26159/125000)⟩, ⟨468, true, (143519/1000000)⟩, ⟨567, true, (26027/250000)⟩, ⟨135, false, (217369/250000)⟩, ⟨145, false, (557617/1000000)⟩, ⟨134, false, (657321/1000000)⟩, ⟨13, true, (450371/1000000)⟩, ⟨589, true, (383771/1000000)⟩, ⟨158, true, (99021/200000)⟩, ⟨145, true, (342679/1000000)⟩, ⟨139, false, (570937/1000000)⟩, ⟨139, true, (92663/250000)⟩, ⟨359, true, (485361/1000000)⟩, ⟨135, true, (712319/1000000)⟩, ⟨134, true, (442383/1000000)⟩, ⟨59, true, (397233/1000000)⟩, ⟨24, true, (328457/1000000)⟩, ⟨679, true, (137287/1000000)⟩, ⟨379, true, (210503/1000000)⟩, ⟨789, true, (2913/20000)⟩, ⟨257, true, (112769/1000000)⟩, ⟨147, true, (156679/1000000)⟩, ⟨146, true, (226099/1000000)⟩, ⟨189, true, (46683/200000)⟩, ⟨69, true, (30503/100000)⟩, ⟨67, true, (24337/125000)⟩, ⟨56, true, (258553/1000000)⟩, ⟨26, true, (142457/1000000)⟩, ⟨345, true, (32631/250000)⟩, ⟨148, true, (117733/500000)⟩, ⟨358, true, (7807/62500)⟩, ⟨156, true, (52579/125000)⟩, ⟨167, true, (45011/200000)⟩, ⟨367, true, (117157/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨359, false, (189/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 39, 40, 41, 42, 46, 47, 48, 49, 51, 52, 53, 54, 58, 61, 65, 69, 73, 74, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [11, 45, 46, 70, 18, 34], ⟨146, false, (48137/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [24, 6, 70, 71, 27, 26], ⟨356, true, (19509/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [25, 7, 71, 72, 43, 24, 68], ⟨456, true, (189267/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [26, 8, 72, 73, 19, 66], ⟨156, false, (57107/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [27, 9, 73, 74, 47, 25, 24], ⟨568, true, (113689/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [55, 67, 70, 73, 32, 31, 29], ⟨137, true, (45231/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [56, 68, 71, 74, 6, 4, 75], ⟨367, true, (59949/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [57, 69, 72, 75, 42, 51, 12], ⟨167, true, (757/3125)⟩⟩]
def state43 : List Endpoint := [⟨167, true, (757/3125)⟩, ⟨367, true, (59949/500000)⟩, ⟨137, true, (45231/100000)⟩, ⟨568, true, (113689/500000)⟩, ⟨156, false, (57107/100000)⟩, ⟨456, true, (189267/1000000)⟩, ⟨356, true, (19509/100000)⟩, ⟨146, false, (48137/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [58, 70, 73, 76, 50, 29, 44], ⟨178, true, (35689/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [5, 1, 24, 73, 31, 6], ⟨457, true, (46647/500000)⟩⟩, ⟨.polynomial 97, [12, 49, 8], ⟨35, true, (62613/100000)⟩⟩, ⟨.polynomial 84, [13, 49, 4], ⟨37, true, (487081/1000000)⟩⟩, ⟨.polynomial 105, [14, 49, 81], ⟨39, true, (570517/1000000)⟩⟩, ⟨.polynomial 51, [90, 88, 27], ⟨48, true, (329519/1000000)⟩⟩, ⟨.polynomial 52, [90, 18, 78], ⟨15, true, (14399/31250)⟩⟩, ⟨.polynomial 53, [54, 90, 10], ⟨58, true, (578931/1000000)⟩⟩]
def state44 : List Endpoint := [⟨58, true, (578931/1000000)⟩, ⟨15, true, (14399/31250)⟩, ⟨48, true, (329519/1000000)⟩, ⟨39, true, (570517/1000000)⟩, ⟨37, true, (487081/1000000)⟩, ⟨35, true, (62613/100000)⟩, ⟨457, true, (46647/500000)⟩, ⟨178, true, (35689/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [25, 88, 14], ⟨235, true, (414543/1000000)⟩⟩, ⟨.polynomial 55, [90, 89, 14], ⟨245, true, (375267/1000000)⟩⟩, ⟨.polynomial 56, [51, 21, 82], ⟨125, true, (467771/1000000)⟩⟩, ⟨.polynomial 106, [19, 89, 54], ⟨134, true, (223091/500000)⟩⟩, ⟨.polynomial 98, [32, 14, 84], ⟨135, true, (731581/1000000)⟩⟩, ⟨.polynomial 99, [33, 52, 83], ⟨359, true, (244887/500000)⟩⟩, ⟨.polynomial 107, [92, 15, 14], ⟨137, true, (227569/500000)⟩⟩, ⟨.polynomial 57, [93, 92, 28], ⟨139, true, (18763/50000)⟩⟩]
def state45 : List Endpoint := [⟨139, true, (18763/50000)⟩, ⟨137, true, (227569/500000)⟩, ⟨359, true, (244887/500000)⟩, ⟨135, true, (731581/1000000)⟩, ⟨134, true, (223091/500000)⟩, ⟨125, true, (467771/1000000)⟩, ⟨245, true, (375267/1000000)⟩, ⟨235, true, (414543/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 108, [14, 58, 88], ⟨145, true, (342973/1000000)⟩⟩, ⟨.polynomial 109, [15, 90, 87], ⟨459, true, (139647/500000)⟩⟩, ⟨.polynomial 58, [90, 41, 18], ⟨156, true, (109837/250000)⟩⟩, ⟨.polynomial 59, [91, 37, 18], ⟨158, true, (105501/200000)⟩⟩, ⟨.polynomial 60, [43, 90, 58], ⟨569, true, (66879/200000)⟩⟩, ⟨.polynomial 85, [39, 91, 61], ⟨589, true, (387643/1000000)⟩⟩, ⟨.polynomial 2, [110, 9, 49, 13, 90], ⟨123, true, (290629/1000000)⟩⟩, ⟨.polynomial 61, [91, 49, 50, 72, 10], ⟨34, false, (707173/1000000)⟩⟩]
def state46 : List Endpoint := [⟨34, false, (707173/1000000)⟩, ⟨123, true, (290629/1000000)⟩, ⟨589, true, (387643/1000000)⟩, ⟨569, true, (66879/200000)⟩, ⟨158, true, (105501/200000)⟩, ⟨156, true, (109837/250000)⟩, ⟨459, true, (139647/500000)⟩, ⟨145, true, (342973/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨34, false, (707173/1000000)⟩, ⟨123, true, (290629/1000000)⟩, ⟨589, true, (387643/1000000)⟩, ⟨569, true, (66879/200000)⟩, ⟨158, true, (105501/200000)⟩, ⟨156, true, (109837/250000)⟩, ⟨459, true, (139647/500000)⟩, ⟨145, true, (342973/1000000)⟩, ⟨139, true, (18763/50000)⟩, ⟨137, true, (227569/500000)⟩, ⟨359, true, (244887/500000)⟩, ⟨135, true, (731581/1000000)⟩, ⟨134, true, (223091/500000)⟩, ⟨125, true, (467771/1000000)⟩, ⟨245, true, (375267/1000000)⟩, ⟨58, true, (578931/1000000)⟩, ⟨15, true, (14399/31250)⟩, ⟨48, true, (329519/1000000)⟩, ⟨39, true, (570517/1000000)⟩, ⟨37, true, (487081/1000000)⟩, ⟨35, true, (62613/100000)⟩, ⟨178, true, (35689/125000)⟩, ⟨167, true, (757/3125)⟩, ⟨367, true, (59949/500000)⟩, ⟨568, true, (113689/500000)⟩, ⟨156, false, (57107/100000)⟩, ⟨456, true, (189267/1000000)⟩, ⟨146, false, (48137/125000)⟩, ⟨56, false, (21933/50000)⟩, ⟨356, false, (88961/250000)⟩, ⟨368, true, (99537/1000000)⟩, ⟨467, true, (39011/250000)⟩, ⟨236, true, (126453/1000000)⟩, ⟨137, false, (35061/62500)⟩, ⟨347, true, (26159/125000)⟩, ⟨567, true, (26027/250000)⟩, ⟨135, false, (217369/250000)⟩, ⟨145, false, (557617/1000000)⟩, ⟨134, false, (657321/1000000)⟩, ⟨13, true, (450371/1000000)⟩, ⟨139, false, (570937/1000000)⟩, ⟨59, true, (397233/1000000)⟩, ⟨24, true, (328457/1000000)⟩, ⟨379, true, (210503/1000000)⟩, ⟨69, true, (30503/100000)⟩, ⟨26, true, (142457/1000000)⟩, ⟨345, true, (32631/250000)⟩, ⟨358, true, (7807/62500)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨359, false, (189/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 31, 33, 38, 39, 40, 41, 43, 45, 47, 48, 49, 50, 51, 55, 60, 61, 63, 69, 72, 73, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 86, [39, 47, 77, 11, 61], ⟨138, true, (141807/1000000)⟩⟩, ⟨.polynomial 62, [40, 24, 20, 70, 34], ⟨36, true, (177007/1000000)⟩⟩, ⟨.polynomial 63, [48, 1, 72, 13, 40], ⟨358, true, (26333/200000)⟩⟩, ⟨.polynomial 4, [14, 71, 13, 72, 43], ⟨356, true, (99473/500000)⟩⟩, ⟨.polynomial 65, [1, 72, 14, 34, 33], ⟨389, true, (17141/100000)⟩⟩, ⟨.polynomial 66, [25, 12, 21, 51, 41], ⟨45, true, (39519/125000)⟩⟩, ⟨.polynomial 7, [26, 71, 81, 17, 64], ⟨357, true, (47829/250000)⟩⟩, ⟨.polynomial 67, [82, 11, 22, 72, 65], ⟨578, true, (155909/1000000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (155909/1000000)⟩, ⟨357, true, (47829/250000)⟩, ⟨45, true, (39519/125000)⟩, ⟨389, true, (17141/100000)⟩, ⟨356, true, (99473/500000)⟩, ⟨358, true, (26333/200000)⟩, ⟨36, true, (177007/1000000)⟩, ⟨138, true, (141807/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 68, [19, 75, 5, 15, 58], ⟨345, true, (136741/1000000)⟩⟩, ⟨.polynomial 110, [16, 44, 35, 74, 34], ⟨457, true, (93347/1000000)⟩⟩, ⟨.polynomial 69, [49, 75, 26, 19, 46], ⟨17, true, (144683/500000)⟩⟩, ⟨.polynomial 70, [80, 14, 79, 16, 40], ⟨169, true, (101109/500000)⟩⟩, ⟨.polynomial 111, [79, 56, 14, 88, 18, 86, 40], ⟨489, true, (103033/500000)⟩⟩, ⟨.polynomial 71, [4, 2, 20, 32, 25, 88, 49], ⟨47, true, (57073/200000)⟩⟩, ⟨.polynomial 15, [25, 59, 30, 46, 53, 85, 75], ⟨126, true, (116583/500000)⟩⟩, ⟨.polynomial 112, [25, 60, 56, 47, 33, 86, 76], ⟨269, true, (197447/1000000)⟩⟩]
def state48 : List Endpoint := [⟨269, true, (197447/1000000)⟩, ⟨126, true, (116583/500000)⟩, ⟨47, true, (57073/200000)⟩, ⟨489, true, (103033/500000)⟩, ⟨169, true, (101109/500000)⟩, ⟨17, true, (144683/500000)⟩, ⟨457, true, (93347/1000000)⟩, ⟨345, true, (136741/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 89, [58, 85, 88, 55, 92, 17, 54], ⟨26, true, (15131/100000)⟩⟩, ⟨.polynomial 72, [11, 86, 43, 56, 93, 28, 55], ⟨56, true, (55583/200000)⟩⟩, ⟨.polynomial 17, [12, 26, 24, 57, 59, 30, 54], ⟨49, true, (242481/500000)⟩⟩, ⟨.polynomial 73, [95, 28, 50, 58, 5, 88, 57], ⟨67, true, (52921/250000)⟩⟩, ⟨.polynomial 74, [2, 28, 23, 59, 61, 89, 56], ⟨69, true, (83911/250000)⟩⟩, ⟨.polynomial 113, [38, 89, 8, 19, 2, 51, 77], ⟨346, true, (131651/1000000)⟩⟩, ⟨.polynomial 76, [35, 98, 38, 94, 100, 48, 49], ⟨25, true, (67487/250000)⟩⟩, ⟨.polynomial 20, [34, 99, 39, 1, 62, 49, 84], ⟨146, true, (244083/1000000)⟩⟩]
def state49 : List Endpoint := [⟨146, true, (244083/1000000)⟩, ⟨25, true, (67487/250000)⟩, ⟨346, true, (131651/1000000)⟩, ⟨69, true, (83911/250000)⟩, ⟨67, true, (52921/250000)⟩, ⟨49, true, (242481/500000)⟩, ⟨56, true, (55583/200000)⟩, ⟨26, true, (15131/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 21, [35, 90, 88, 58, 32, 14, 76], ⟨147, true, (162723/1000000)⟩⟩, ⟨.polynomial 114, [67, 90, 39, 14, 2, 0, 78], ⟨45, true, (322867/1000000)⟩⟩, ⟨.polynomial 78, [17, 14, 33, 94, 38, 29, 62], ⟨469, true, (48017/200000)⟩⟩, ⟨.polynomial 28, [47, 89, 43, 70, 66, 90, 63], ⟨79, true, (226697/1000000)⟩⟩, ⟨.polynomial 90, [95, 0, 43, 94, 45, 91, 87], ⟨789, true, (76499/500000)⟩⟩, ⟨.polynomial 30, [20, 91, 40, 95, 41, 92, 66], ⟨379, true, (109617/500000)⟩⟩, ⟨.polynomial 91, [35, 96, 6, 93, 56, 92, 67], ⟨679, true, (145549/1000000)⟩⟩, ⟨.polynomial 80, [29, 107, 9], ⟨34, true, (200829/500000)⟩⟩]
def state50 : List Endpoint := [⟨34, true, (200829/500000)⟩, ⟨679, true, (145549/1000000)⟩, ⟨379, true, (109617/500000)⟩, ⟨789, true, (76499/500000)⟩, ⟨79, true, (226697/1000000)⟩, ⟨469, true, (48017/200000)⟩, ⟨45, true, (322867/1000000)⟩, ⟨147, true, (162723/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨34, true, (200829/500000)⟩, ⟨679, true, (145549/1000000)⟩, ⟨379, true, (109617/500000)⟩, ⟨789, true, (76499/500000)⟩, ⟨79, true, (226697/1000000)⟩, ⟨469, true, (48017/200000)⟩, ⟨45, true, (322867/1000000)⟩, ⟨147, true, (162723/1000000)⟩, ⟨146, true, (244083/1000000)⟩, ⟨346, true, (131651/1000000)⟩, ⟨69, true, (83911/250000)⟩, ⟨67, true, (52921/250000)⟩, ⟨56, true, (55583/200000)⟩, ⟨26, true, (15131/100000)⟩, ⟨269, true, (197447/1000000)⟩, ⟨126, true, (116583/500000)⟩, ⟨169, true, (101109/500000)⟩, ⟨17, true, (144683/500000)⟩, ⟨457, true, (93347/1000000)⟩, ⟨345, true, (136741/1000000)⟩, ⟨578, true, (155909/1000000)⟩, ⟨357, true, (47829/250000)⟩, ⟨389, true, (17141/100000)⟩, ⟨356, true, (99473/500000)⟩, ⟨358, true, (26333/200000)⟩, ⟨36, true, (177007/1000000)⟩, ⟨34, false, (707173/1000000)⟩, ⟨156, true, (109837/250000)⟩, ⟨139, true, (18763/50000)⟩, ⟨137, true, (227569/500000)⟩, ⟨48, true, (329519/1000000)⟩, ⟨178, true, (35689/125000)⟩, ⟨167, true, (757/3125)⟩, ⟨367, true, (59949/500000)⟩, ⟨568, true, (113689/500000)⟩, ⟨236, true, (126453/1000000)⟩, ⟨137, false, (35061/62500)⟩, ⟨135, false, (217369/250000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 37, 40, 41, 49, 53, 54, 55, 56, 64, 65, 68, 80, 81, 82, 83, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 111] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 93, [25, 12, 23], ⟨35, true, (163467/250000)⟩⟩, ⟨.polynomial 81, [26, 12, 34], ⟨37, true, (508589/1000000)⟩⟩, ⟨.polynomial 31, [63, 19, 53], ⟨15, true, (237683/500000)⟩⟩, ⟨.polynomial 32, [15, 63, 37], ⟨58, true, (598293/1000000)⟩⟩, ⟨.polynomial 33, [65, 8, 53], ⟨59, true, (412697/1000000)⟩⟩, ⟨.polynomial 34, [40, 62, 28], ⟨235, true, (418399/1000000)⟩⟩, ⟨.polynomial 103, [15, 61, 14], ⟨134, true, (234367/500000)⟩⟩, ⟨.polynomial 104, [28, 36, 58], ⟨135, true, (369727/500000)⟩⟩]
def state51 : List Endpoint := [⟨135, true, (369727/500000)⟩, ⟨134, true, (234367/500000)⟩, ⟨235, true, (418399/1000000)⟩, ⟨59, true, (412697/1000000)⟩, ⟨58, true, (598293/1000000)⟩, ⟨15, true, (237683/500000)⟩, ⟨37, true, (508589/1000000)⟩, ⟨35, true, (163467/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 115, [45, 36, 47], ⟨359, false, (46451/62500)⟩⟩, ⟨.polynomial 38, [30, 11, 58], ⟨359, true, (10071/20000)⟩⟩, ⟨.polynomial 40, [65, 64, 26], ⟨139, true, (194109/500000)⟩⟩, ⟨.polynomial 82, [47, 0, 49], ⟨379, false, (24167/62500)⟩⟩, ⟨.polynomial 82, [48, 14, 50], ⟨139, false, (69457/125000)⟩⟩, ⟨.polynomial 41, [31, 20, 64], ⟨145, true, (34907/100000)⟩⟩, ⟨.polynomial 116, [32, 66, 63], ⟨459, true, (279347/1000000)⟩⟩, ⟨.polynomial 42, [66, 35, 46], ⟨158, true, (534421/1000000)⟩⟩]
def state52 : List Endpoint := [⟨158, true, (534421/1000000)⟩, ⟨459, true, (279347/1000000)⟩, ⟨145, true, (34907/100000)⟩, ⟨139, false, (69457/125000)⟩, ⟨379, false, (24167/62500)⟩, ⟨139, true, (194109/500000)⟩, ⟨359, true, (10071/20000)⟩, ⟨359, false, (46451/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [36, 65, 19], ⟨589, true, (401907/1000000)⟩⟩, ⟨.polynomial 44, [14], ⟨13, true, (237683/500000)⟩⟩, ⟨.polynomial 45, [4], ⟨134, false, (65093/100000)⟩⟩, ⟨.polynomial 45, [12], ⟨145, false, (265633/500000)⟩⟩, ⟨.polynomial 46, [39], ⟨135, false, (863259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [47, 30, 83, 46, 82, 42, 39], ⟨567, true, (3313/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 45, 34, 47, 52, 78, 75], ⟨468, true, (36671/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [70, 77, 33, 48, 19, 47, 6], ⟨568, true, (48287/200000)⟩⟩]
def state53 : List Endpoint := [⟨568, true, (48287/200000)⟩, ⟨468, true, (36671/250000)⟩, ⟨567, true, (3313/31250)⟩, ⟨135, false, (863259/1000000)⟩, ⟨145, false, (265633/500000)⟩, ⟨134, false, (65093/100000)⟩, ⟨13, true, (237683/500000)⟩, ⟨589, true, (401907/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 75, 41, 85, 37, 81, 39], ⟨267, true, (120967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [71, 76, 42, 86, 25, 44, 18], ⟨347, true, (55213/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [72, 77, 43, 87, 25, 18], ⟨357, true, (98167/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [73, 78, 44, 88, 9, 6], ⟨137, false, (552989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [74, 79, 45, 89, 34, 14], ⟨457, true, (94683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [75, 80, 46, 90, 25, 13], ⟨578, true, (39903/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [75, 6, 90, 42, 93, 24, 89], ⟨236, true, (63763/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [73, 36, 45, 89, 90, 87, 53], ⟨368, true, (101319/1000000)⟩⟩]
def state54 : List Endpoint := [⟨368, true, (101319/1000000)⟩, ⟨236, true, (63763/500000)⟩, ⟨578, true, (39903/250000)⟩, ⟨457, true, (94683/1000000)⟩, ⟨137, false, (552989/1000000)⟩, ⟨357, true, (98167/500000)⟩, ⟨347, true, (55213/250000)⟩, ⟨267, true, (120967/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [11, 59, 87, 55, 11], ⟨356, false, (330911/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 1,9, true⟩, [12, 60, 88, 56, 22, 83], ⟨169, true, (207599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 85, 63, 7, 16, 31], ⟨17, true, (3773/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [7, 67, 68, 90, 17, 33], ⟨36, true, (943/5000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [8, 68, 69, 91, 84, 33, 97], ⟨56, false, (21017/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 69, 70, 92, 30, 11], ⟨346, true, (34693/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [25, 4, 92, 93, 30, 28], ⟨356, true, (208041/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [26, 5, 93, 94, 58, 25, 24], ⟨456, true, (98073/500000)⟩⟩]
def state55 : List Endpoint := [⟨456, true, (98073/500000)⟩, ⟨356, true, (208041/1000000)⟩, ⟨346, true, (34693/250000)⟩, ⟨56, false, (21017/50000)⟩, ⟨36, true, (943/5000)⟩, ⟨17, true, (3773/12500)⟩, ⟨169, true, (207599/1000000)⟩, ⟨356, false, (330911/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨456, true, (98073/500000)⟩, ⟨356, true, (208041/1000000)⟩, ⟨346, true, (34693/250000)⟩, ⟨56, false, (21017/50000)⟩, ⟨36, true, (943/5000)⟩, ⟨17, true, (3773/12500)⟩, ⟨169, true, (207599/1000000)⟩, ⟨356, false, (330911/1000000)⟩, ⟨368, true, (101319/1000000)⟩, ⟨236, true, (63763/500000)⟩, ⟨578, true, (39903/250000)⟩, ⟨457, true, (94683/1000000)⟩, ⟨137, false, (552989/1000000)⟩, ⟨357, true, (98167/500000)⟩, ⟨347, true, (55213/250000)⟩, ⟨267, true, (120967/1000000)⟩, ⟨468, true, (36671/250000)⟩, ⟨567, true, (3313/31250)⟩, ⟨135, false, (863259/1000000)⟩, ⟨145, false, (265633/500000)⟩, ⟨134, false, (65093/100000)⟩, ⟨13, true, (237683/500000)⟩, ⟨145, true, (34907/100000)⟩, ⟨139, false, (69457/125000)⟩, ⟨379, false, (24167/62500)⟩, ⟨139, true, (194109/500000)⟩, ⟨359, false, (46451/62500)⟩, ⟨135, true, (369727/500000)⟩, ⟨134, true, (234367/500000)⟩, ⟨59, true, (412697/1000000)⟩, ⟨679, true, (145549/1000000)⟩, ⟨379, true, (109617/500000)⟩, ⟨789, true, (76499/500000)⟩, ⟨147, true, (162723/1000000)⟩, ⟨146, true, (244083/1000000)⟩, ⟨69, true, (83911/250000)⟩, ⟨67, true, (52921/250000)⟩, ⟨56, true, (55583/200000)⟩, ⟨26, true, (15131/100000)⟩, ⟨345, true, (136741/1000000)⟩, ⟨358, true, (26333/200000)⟩, ⟨156, true, (109837/250000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 31, 32, 33, 35, 41, 42, 43, 47, 48, 50, 51, 52, 53, 59, 64, 67, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [23, 6, 57, 58, 18, 53], ⟨156, false, (558727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [46, 53, 56, 12, 29, 28, 26], ⟨137, true, (236751/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [47, 54, 57, 13, 4, 3, 59], ⟨367, true, (24953/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [48, 55, 58, 14, 37, 44, 9], ⟨167, true, (260583/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [3, 0, 21, 58, 26, 4], ⟨457, true, (49441/500000)⟩⟩, ⟨.polynomial 117, [9, 70, 7], ⟨34, true, (105093/250000)⟩⟩, ⟨.polynomial 97, [10, 43, 7], ⟨35, true, (168639/250000)⟩⟩, ⟨.polynomial 84, [11, 43, 4], ⟨37, true, (525049/1000000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (525049/1000000)⟩, ⟨35, true, (168639/250000)⟩, ⟨34, true, (105093/250000)⟩, ⟨457, true, (49441/500000)⟩, ⟨167, true, (260583/1000000)⟩, ⟨367, true, (24953/200000)⟩, ⟨137, true, (236751/500000)⟩, ⟨156, false, (558727/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 105, [12, 43, 65], ⟨39, true, (154311/250000)⟩⟩, ⟨.polynomial 51, [74, 72, 25], ⟨48, true, (83171/250000)⟩⟩, ⟨.polynomial 52, [74, 15, 64], ⟨15, true, (3049/6250)⟩⟩, ⟨.polynomial 54, [20, 71, 12], ⟨235, true, (428567/1000000)⟩⟩, ⟨.polynomial 118, [21, 27, 9], ⟨237, true, (186629/500000)⟩⟩, ⟨.polynomial 106, [15, 71, 47], ⟨134, true, (95171/200000)⟩⟩, ⟨.polynomial 98, [27, 12, 68], ⟨135, true, (190709/250000)⟩⟩, ⟨.polynomial 99, [28, 46, 67], ⟨359, true, (63571/125000)⟩⟩]
def state57 : List Endpoint := [⟨359, true, (63571/125000)⟩, ⟨135, true, (190709/250000)⟩, ⟨134, true, (95171/200000)⟩, ⟨237, true, (186629/500000)⟩, ⟨235, true, (428567/1000000)⟩, ⟨15, true, (3049/6250)⟩, ⟨48, true, (83171/250000)⟩, ⟨39, true, (154311/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 107, [74, 13, 12], ⟨137, true, (119587/250000)⟩⟩, ⟨.polynomial 107, [29, 75, 14], ⟨167, false, (41903/125000)⟩⟩, ⟨.polynomial 57, [76, 75, 24], ⟨139, true, (393599/1000000)⟩⟩, ⟨.polynomial 108, [14, 52, 73], ⟨145, true, (70921/200000)⟩⟩, ⟨.polynomial 109, [15, 75, 72], ⟨459, true, (142441/500000)⟩⟩, ⟨.polynomial 58, [75, 38, 17], ⟨156, true, (459599/1000000)⟩⟩, ⟨.polynomial 60, [39, 74, 52], ⟨569, true, (68913/200000)⟩⟩, ⟨.polynomial 85, [33, 75, 55], ⟨589, true, (40561/100000)⟩⟩]
def state58 : List Endpoint := [⟨589, true, (40561/100000)⟩, ⟨569, true, (68913/200000)⟩, ⟨156, true, (459599/1000000)⟩, ⟨459, true, (142441/500000)⟩, ⟨145, true, (70921/200000)⟩, ⟨139, true, (393599/1000000)⟩, ⟨167, false, (41903/125000)⟩, ⟨137, true, (119587/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 2, [90, 9, 45, 12, 75], ⟨123, true, (313373/1000000)⟩⟩, ⟨.polynomial 119, [91, 65, 18, 87, 72], ⟨38, true, (49787/500000)⟩⟩, ⟨.polynomial 61, [77, 46, 47, 65, 11], ⟨34, false, (41419/62500)⟩⟩, ⟨.polynomial 86, [48, 67, 1, 12, 78], ⟨138, true, (15807/100000)⟩⟩, ⟨.polynomial 62, [49, 25, 20, 86, 40], ⟨36, true, (6111/31250)⟩⟩, ⟨.polynomial 120, [4, 26, 16, 87, 41], ⟨236, true, (33369/250000)⟩⟩, ⟨.polynomial 63, [69, 2, 89, 15, 50], ⟨358, true, (71097/500000)⟩⟩, ⟨.polynomial 4, [16, 88, 15, 89, 54], ⟨356, true, (106397/500000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (106397/500000)⟩, ⟨358, true, (71097/500000)⟩, ⟨236, true, (33369/250000)⟩, ⟨36, true, (6111/31250)⟩, ⟨138, true, (15807/100000)⟩, ⟨34, false, (41419/62500)⟩, ⟨38, true, (49787/500000)⟩, ⟨123, true, (313373/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨356, true, (106397/500000)⟩, ⟨358, true, (71097/500000)⟩, ⟨236, true, (33369/250000)⟩, ⟨36, true, (6111/31250)⟩, ⟨34, false, (41419/62500)⟩, ⟨589, true, (40561/100000)⟩, ⟨569, true, (68913/200000)⟩, ⟨156, true, (459599/1000000)⟩, ⟨459, true, (142441/500000)⟩, ⟨145, true, (70921/200000)⟩, ⟨139, true, (393599/1000000)⟩, ⟨167, false, (41903/125000)⟩, ⟨137, true, (119587/250000)⟩, ⟨359, true, (63571/125000)⟩, ⟨135, true, (190709/250000)⟩, ⟨134, true, (95171/200000)⟩, ⟨15, true, (3049/6250)⟩, ⟨48, true, (83171/250000)⟩, ⟨39, true, (154311/250000)⟩, ⟨35, true, (168639/250000)⟩, ⟨34, true, (105093/250000)⟩, ⟨167, true, (260583/1000000)⟩, ⟨367, true, (24953/200000)⟩, ⟨456, true, (98073/500000)⟩, ⟨56, false, (21017/50000)⟩, ⟨356, false, (330911/1000000)⟩, ⟨368, true, (101319/1000000)⟩, ⟨137, false, (552989/1000000)⟩, ⟨347, true, (55213/250000)⟩, ⟨567, true, (3313/31250)⟩, ⟨135, false, (863259/1000000)⟩, ⟨145, false, (265633/500000)⟩, ⟨134, false, (65093/100000)⟩, ⟨13, true, (237683/500000)⟩, ⟨379, false, (24167/62500)⟩, ⟨359, false, (46451/62500)⟩, ⟨59, true, (412697/1000000)⟩, ⟨69, true, (83911/250000)⟩, ⟨26, true, (15131/100000)⟩, ⟨345, true, (136741/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 28, 29, 32, 35, 39, 40, 44, 46, 49, 50, 51, 52, 53, 56, 58, 61, 67, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 65, [1, 55, 13, 26, 25], ⟨389, true, (48919/250000)⟩⟩, ⟨.polynomial 66, [20, 10, 17, 40, 31], ⟨45, true, (88591/250000)⟩⟩, ⟨.polynomial 7, [21, 54, 64, 16, 49], ⟨357, true, (12659/62500)⟩⟩, ⟨.polynomial 68, [17, 57, 4, 12, 45], ⟨345, true, (146613/1000000)⟩⟩, ⟨.polynomial 69, [37, 56, 20, 16, 34], ⟨17, true, (321533/1000000)⟩⟩, ⟨.polynomial 121, [17, 56, 15, 57, 35], ⟨179, true, (18787/200000)⟩⟩, ⟨.polynomial 70, [62, 12, 61, 13, 31], ⟨169, true, (56501/250000)⟩⟩, ⟨.polynomial 122, [35, 57, 4, 60, 41], ⟨457, true, (12729/125000)⟩⟩]
def state60 : List Endpoint := [⟨457, true, (12729/125000)⟩, ⟨169, true, (56501/250000)⟩, ⟨179, true, (18787/200000)⟩, ⟨17, true, (321533/1000000)⟩, ⟨345, true, (146613/1000000)⟩, ⟨357, true, (12659/62500)⟩, ⟨45, true, (88591/250000)⟩, ⟨389, true, (48919/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 111, [62, 45, 13, 71, 16, 69, 32], ⟨489, true, (28379/125000)⟩⟩, ⟨.polynomial 112, [22, 47, 45, 11, 27, 67, 58], ⟨269, true, (108067/500000)⟩⟩, ⟨.polynomial 72, [8, 66, 33, 43, 73, 24, 42], ⟨56, true, (15143/50000)⟩⟩, ⟨.polynomial 17, [9, 21, 19, 44, 47, 26, 41], ⟨49, true, (34121/62500)⟩⟩, ⟨.polynomial 123, [1, 24, 41, 45, 74, 68, 42], ⟨67, true, (118109/500000)⟩⟩, ⟨.polynomial 74, [2, 23, 19, 46, 49, 69, 43], ⟨69, true, (372287/1000000)⟩⟩, ⟨.polynomial 113, [31, 69, 5, 17, 2, 40, 60], ⟨346, true, (149059/1000000)⟩⟩, ⟨.polynomial 20, [29, 78, 31, 0, 48, 38, 64], ⟨146, true, (270283/1000000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (270283/1000000)⟩, ⟨346, true, (149059/1000000)⟩, ⟨69, true, (372287/1000000)⟩, ⟨67, true, (118109/500000)⟩, ⟨49, true, (34121/62500)⟩, ⟨56, true, (15143/50000)⟩, ⟨269, true, (108067/500000)⟩, ⟨489, true, (28379/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 21, [30, 69, 67, 44, 26, 8, 51], ⟨147, true, (177019/1000000)⟩⟩, ⟨.polynomial 124, [40, 12, 6, 0, 80, 69, 28], ⟨45, true, (46733/125000)⟩⟩, ⟨.polynomial 125, [38, 24, 14, 4, 0, 73, 67], ⟨469, true, (267197/1000000)⟩⟩, ⟨.polynomial 30, [15, 13, 33, 72, 34, 69, 50], ⟨379, true, (6069/25000)⟩⟩, ⟨.polynomial 91, [27, 73, 4, 70, 43, 14, 51], ⟨679, true, (162449/1000000)⟩⟩, ⟨.polynomial 80, [24, 84, 6], ⟨34, true, (437611/1000000)⟩⟩, ⟨.polynomial 93, [25, 11, 22], ⟨35, true, (355603/500000)⟩⟩, ⟨.polynomial 81, [26, 10, 45], ⟨37, true, (111307/200000)⟩⟩]
def state62 : List Endpoint := [⟨37, true, (111307/200000)⟩, ⟨35, true, (355603/500000)⟩, ⟨34, true, (437611/1000000)⟩, ⟨679, true, (162449/1000000)⟩, ⟨379, true, (6069/25000)⟩, ⟨469, true, (267197/1000000)⟩, ⟨45, true, (46733/125000)⟩, ⟨147, true, (177019/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨37, true, (111307/200000)⟩, ⟨35, true, (355603/500000)⟩, ⟨34, true, (437611/1000000)⟩, ⟨679, true, (162449/1000000)⟩, ⟨379, true, (6069/25000)⟩, ⟨469, true, (267197/1000000)⟩, ⟨147, true, (177019/1000000)⟩, ⟨146, true, (270283/1000000)⟩, ⟨346, true, (149059/1000000)⟩, ⟨67, true, (118109/500000)⟩, ⟨56, true, (15143/50000)⟩, ⟨269, true, (108067/500000)⟩, ⟨457, true, (12729/125000)⟩, ⟨169, true, (56501/250000)⟩, ⟨17, true, (321533/1000000)⟩, ⟨345, true, (146613/1000000)⟩, ⟨357, true, (12659/62500)⟩, ⟨389, true, (48919/250000)⟩, ⟨356, true, (106397/500000)⟩, ⟨358, true, (71097/500000)⟩, ⟨36, true, (6111/31250)⟩, ⟨34, false, (41419/62500)⟩, ⟨156, true, (459599/1000000)⟩, ⟨139, true, (393599/1000000)⟩, ⟨137, true, (119587/250000)⟩, ⟨167, true, (260583/1000000)⟩, ⟨367, true, (24953/200000)⟩, ⟨137, false, (552989/1000000)⟩, ⟨135, false, (863259/1000000)⟩, ⟨179, false, (106957/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨459, false, (11817377/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 16, 17, 19, 20, 21, 23, 24, 25, 27, 28, 31, 34, 36, 45, 46, 51, 54, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 31, [48, 14, 40], ⟨15, true, (507533/1000000)⟩⟩, ⟨.polynomial 103, [9, 45, 8], ⟨134, true, (256171/500000)⟩⟩, ⟨.polynomial 104, [18, 26, 42], ⟨135, true, (193473/250000)⟩⟩, ⟨.polynomial 115, [31, 26, 33], ⟨359, false, (35933/50000)⟩⟩, ⟨.polynomial 38, [20, 8, 42], ⟨359, true, (8411/15625)⟩⟩, ⟨.polynomial 40, [49, 48, 18], ⟨139, true, (103001/250000)⟩⟩, ⟨.polynomial 82, [33, 10, 35], ⟨139, false, (524143/1000000)⟩⟩, ⟨.polynomial 41, [19, 13, 47], ⟨145, true, (371851/1000000)⟩⟩]
def state63 : List Endpoint := [⟨145, true, (371851/1000000)⟩, ⟨139, false, (524143/1000000)⟩, ⟨139, true, (103001/250000)⟩, ⟨359, true, (8411/15625)⟩, ⟨359, false, (35933/50000)⟩, ⟨135, true, (193473/250000)⟩, ⟨134, true, (256171/500000)⟩, ⟨15, true, (507533/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 116, [20, 49, 46], ⟨459, true, (35979/125000)⟩⟩, ⟨.polynomial 44, [8], ⟨13, true, (507533/1000000)⟩⟩, ⟨.polynomial 45, [2], ⟨134, false, (628149/1000000)⟩⟩, ⟨.polynomial 45, [9], ⟨145, false, (243829/500000)⟩⟩, ⟨.polynomial 46, [27], ⟨135, false, (853387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [34, 21, 62, 33, 61, 29, 25], ⟨567, true, (55489/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [49, 54, 28, 62, 16, 29, 12], ⟨347, true, (239153/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [50, 55, 29, 63, 16, 12], ⟨357, true, (209267/1000000)⟩⟩]
def state64 : List Endpoint := [⟨357, true, (209267/1000000)⟩, ⟨347, true, (239153/1000000)⟩, ⟨567, true, (55489/500000)⟩, ⟨135, false, (853387/1000000)⟩, ⟨145, false, (243829/500000)⟩, ⟨134, false, (628149/1000000)⟩, ⟨13, true, (507533/1000000)⟩, ⟨459, true, (35979/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [51, 56, 30, 64, 6, 3], ⟨137, false, (541367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [50, 22, 28, 63, 64, 62, 34], ⟨368, true, (51947/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [5, 40, 62, 36, 5], ⟨356, false, (75197/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 1,9, true⟩, [6, 41, 63, 37, 13, 58], ⟨169, true, (232023/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [7, 60, 44, 4, 35, 12], ⟨457, true, (53581/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [4, 46, 47, 65, 11, 21], ⟨36, true, (212573/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 47, 48, 66, 20, 7], ⟨346, true, (159159/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [6, 48, 49, 67, 12, 29], ⟨146, false, (345067/1000000)⟩⟩]
def state65 : List Endpoint := [⟨146, false, (345067/1000000)⟩, ⟨346, true, (159159/1000000)⟩, ⟨36, true, (212573/1000000)⟩, ⟨457, true, (53581/500000)⟩, ⟨169, true, (232023/1000000)⟩, ⟨356, false, (75197/250000)⟩, ⟨368, true, (51947/500000)⟩, ⟨137, false, (541367/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [17, 4, 67, 68, 21, 19], ⟨356, true, (116413/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [18, 5, 68, 69, 40, 17, 16], ⟨456, true, (105817/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [19, 6, 69, 70, 13, 65], ⟨156, false, (534049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [59, 65, 68, 6, 25, 24, 21], ⟨137, true, (125827/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [60, 66, 69, 7, 5, 3, 71], ⟨367, true, (16711/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [61, 67, 70, 8, 36, 51, 9], ⟨167, true, (284533/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,9, false⟩, [3, 0, 16, 70, 26, 24, 73], ⟨379, false, (342359/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [4, 1, 17, 71, 23, 5], ⟨457, true, (57063/500000)⟩⟩]
def state66 : List Endpoint := [⟨457, true, (57063/500000)⟩, ⟨379, false, (342359/1000000)⟩, ⟨167, true, (284533/1000000)⟩, ⟨367, true, (16711/125000)⟩, ⟨137, true, (125827/250000)⟩, ⟨156, false, (534049/1000000)⟩, ⟨456, true, (105817/500000)⟩, ⟨356, true, (116413/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨457, true, (57063/500000)⟩, ⟨379, false, (342359/1000000)⟩, ⟨167, true, (284533/1000000)⟩, ⟨367, true, (16711/125000)⟩, ⟨137, true, (125827/250000)⟩, ⟨156, false, (534049/1000000)⟩, ⟨456, true, (105817/500000)⟩, ⟨356, true, (116413/500000)⟩, ⟨146, false, (345067/1000000)⟩, ⟨346, true, (159159/1000000)⟩, ⟨36, true, (212573/1000000)⟩, ⟨356, false, (75197/250000)⟩, ⟨368, true, (51947/500000)⟩, ⟨137, false, (541367/1000000)⟩, ⟨357, true, (209267/1000000)⟩, ⟨347, true, (239153/1000000)⟩, ⟨567, true, (55489/500000)⟩, ⟨135, false, (853387/1000000)⟩, ⟨145, false, (243829/500000)⟩, ⟨134, false, (628149/1000000)⟩, ⟨13, true, (507533/1000000)⟩, ⟨139, false, (524143/1000000)⟩, ⟨679, true, (162449/1000000)⟩, ⟨379, true, (6069/25000)⟩, ⟨147, true, (177019/1000000)⟩, ⟨146, true, (270283/1000000)⟩, ⟨67, true, (118109/500000)⟩, ⟨56, true, (15143/50000)⟩, ⟨345, true, (146613/1000000)⟩, ⟨358, true, (71097/500000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 35, 36, 38, 39, 41, 42, 47, 51, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,1, false⟩, [5, 2, 16, 37, 18, 25], ⟨147, false, (63583/250000)⟩⟩, ⟨.polynomial 97, [11, 28, 8], ⟨35, true, (748259/1000000)⟩⟩, ⟨.polynomial 84, [12, 28, 5], ⟨37, true, (582479/1000000)⟩⟩, ⟨.polynomial 106, [12, 44, 28], ⟨134, true, (261221/500000)⟩⟩, ⟨.polynomial 0, [21, 11, 45], ⟨156, false, (527561/1000000)⟩⟩, ⟨.polynomial 98, [19, 9, 42], ⟨135, true, (32223/40000)⟩⟩, ⟨.polynomial 98, [23, 10, 43], ⟨357, false, (257079/1000000)⟩⟩, ⟨.polynomial 99, [21, 30, 42], ⟨359, true, (545027/1000000)⟩⟩]
def state67 : List Endpoint := [⟨359, true, (545027/1000000)⟩, ⟨357, false, (257079/1000000)⟩, ⟨135, true, (32223/40000)⟩, ⟨156, false, (527561/1000000)⟩, ⟨134, true, (261221/500000)⟩, ⟨37, true, (582479/1000000)⟩, ⟨35, true, (748259/1000000)⟩, ⟨147, false, (63583/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 107, [49, 11, 10], ⟨137, true, (511221/1000000)⟩⟩, ⟨.polynomial 107, [22, 50, 11], ⟨367, false, (81917/500000)⟩⟩, ⟨.polynomial 107, [23, 51, 13], ⟨167, false, (314679/1000000)⟩⟩, ⟨.polynomial 108, [11, 35, 48], ⟨145, true, (76829/200000)⟩⟩, ⟨.polynomial 109, [12, 50, 47], ⟨459, true, (150063/500000)⟩⟩, ⟨.polynomial 58, [50, 29, 15], ⟨156, true, (488511/1000000)⟩⟩, ⟨.polynomial 60, [30, 49, 36], ⟨569, true, (366427/1000000)⟩⟩, ⟨.polynomial 119, [61, 44, 13, 58, 46], ⟨38, true, (54989/500000)⟩⟩]
def state68 : List Endpoint := [⟨38, true, (54989/500000)⟩, ⟨569, true, (366427/1000000)⟩, ⟨156, true, (488511/1000000)⟩, ⟨459, true, (150063/500000)⟩, ⟨145, true, (76829/200000)⟩, ⟨167, false, (314679/1000000)⟩, ⟨367, false, (81917/500000)⟩, ⟨137, true, (511221/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 126, [49, 27, 14, 56, 8], ⟨36, false, (33099/100000)⟩⟩, ⟨.polynomial 62, [37, 20, 14, 58, 30], ⟨36, true, (45079/200000)⟩⟩, ⟨.polynomial 127, [38, 30, 2, 59, 1], ⟨138, true, (190209/1000000)⟩⟩, ⟨.polynomial 63, [47, 0, 61, 13, 38], ⟨358, true, (10229/62500)⟩⟩, ⟨.polynomial 128, [61, 43, 11, 60, 10], ⟨139, true, (85599/200000)⟩⟩, ⟨.polynomial 128, [62, 44, 12, 61, 42], ⟨367, true, (6689/50000)⟩⟩, ⟨.polynomial 7, [20, 59, 66, 16, 15], ⟨15, true, (562109/1000000)⟩⟩, ⟨.polynomial 129, [0, 29, 50, 11, 18], ⟨45, true, (446021/1000000)⟩⟩]
def state69 : List Endpoint := [⟨45, true, (446021/1000000)⟩, ⟨15, true, (562109/1000000)⟩, ⟨367, true, (6689/50000)⟩, ⟨139, true, (85599/200000)⟩, ⟨358, true, (10229/62500)⟩, ⟨138, true, (190209/1000000)⟩, ⟨36, true, (45079/200000)⟩, ⟨36, false, (33099/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨45, true, (446021/1000000)⟩, ⟨15, true, (562109/1000000)⟩, ⟨367, true, (6689/50000)⟩, ⟨139, true, (85599/200000)⟩, ⟨358, true, (10229/62500)⟩, ⟨36, true, (45079/200000)⟩, ⟨569, true, (366427/1000000)⟩, ⟨156, true, (488511/1000000)⟩, ⟨459, true, (150063/500000)⟩, ⟨145, true, (76829/200000)⟩, ⟨167, false, (314679/1000000)⟩, ⟨137, true, (511221/1000000)⟩, ⟨359, true, (545027/1000000)⟩, ⟨357, false, (257079/1000000)⟩, ⟨135, true, (32223/40000)⟩, ⟨156, false, (527561/1000000)⟩, ⟨134, true, (261221/500000)⟩, ⟨37, true, (582479/1000000)⟩, ⟨147, false, (63583/250000)⟩, ⟨379, false, (342359/1000000)⟩, ⟨456, true, (105817/500000)⟩, ⟨146, false, (345067/1000000)⟩, ⟨347, true, (239153/1000000)⟩, ⟨135, false, (853387/1000000)⟩, ⟨134, false, (628149/1000000)⟩, ⟨13, true, (507533/1000000)⟩, ⟨56, true, (15143/50000)⟩, ⟨158, false, (10430454107/12600200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 25, 30, 32, 39, 41, 43, 44, 51, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 68, 69] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 130, [26, 32, 37, 7, 28], ⟨567, true, (111513/1000000)⟩⟩, ⟨.polynomial 68, [15, 35, 5, 10, 28], ⟨345, true, (41613/250000)⟩⟩, ⟨.polynomial 131, [27, 11, 3, 18, 25], ⟨14, true, (572583/1000000)⟩⟩, ⟨.polynomial 132, [28, 10, 4, 39, 26], ⟨16, true, (87947/250000)⟩⟩, ⟨.polynomial 133, [40, 35, 7, 11, 27], ⟨169, true, (51027/200000)⟩⟩, ⟨.polynomial 121, [16, 36, 8, 37, 28], ⟨179, true, (102353/1000000)⟩⟩, ⟨.polynomial 134, [44, 13, 2, 26, 27], ⟨56, true, (43427/125000)⟩⟩, ⟨.polynomial 135, [0, 2, 3, 13, 22], ⟨69, true, (82471/200000)⟩⟩]
def state70 : List Endpoint := [⟨69, true, (82471/200000)⟩, ⟨56, true, (43427/125000)⟩, ⟨179, true, (102353/1000000)⟩, ⟨169, true, (51027/200000)⟩, ⟨16, true, (87947/250000)⟩, ⟨14, true, (572583/1000000)⟩, ⟨345, true, (41613/250000)⟩, ⟨567, true, (111513/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 136, [44, 7, 10, 15, 18], ⟨356, true, (240637/1000000)⟩⟩, ⟨.polynomial 137, [26, 41, 46, 20, 22], ⟨17, true, (395653/1000000)⟩⟩, ⟨.polynomial 138, [32, 4, 21, 43, 28], ⟨379, true, (283179/1000000)⟩⟩, ⟨.polynomial 138, [33, 5, 22, 44, 30], ⟨147, true, (3287/15625)⟩⟩, ⟨.polynomial 139, [23, 11, 14, 44, 22], ⟨357, true, (110349/500000)⟩⟩, ⟨.polynomial 140, [49, 50, 15, 14, 24, 6, 43], ⟨167, true, (59659/200000)⟩⟩, ⟨.polynomial 140, [50, 51, 16, 15, 25, 7, 24], ⟨35, true, (41543/50000)⟩⟩, ⟨.polynomial 140, [25, 45, 51, 52, 17, 16, 26], ⟨56, false, (187753/500000)⟩⟩]
def state71 : List Endpoint := [⟨56, false, (187753/500000)⟩, ⟨35, true, (41543/50000)⟩, ⟨167, true, (59659/200000)⟩, ⟨357, true, (110349/500000)⟩, ⟨147, true, (3287/15625)⟩, ⟨379, true, (283179/1000000)⟩, ⟨17, true, (395653/1000000)⟩, ⟨356, true, (240637/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 141, [14, 8, 24, 21, 28, 54, 0], ⟨349, true, (497919/1000000)⟩⟩, ⟨.polynomial 142, [14, 8, 13, 15, 55, 31, 47], ⟨146, true, (309481/1000000)⟩⟩, ⟨.polynomial 143, [15, 5, 6, 3, 8, 16, 41], ⟨47, true, (26879/62500)⟩⟩, ⟨.polynomial 144, [1, 6, 5, 17, 7, 10, 42], ⟨467, true, (197537/1000000)⟩⟩, ⟨.polynomial 72, [20, 56, 40, 45, 58, 34, 44], ⟨56, true, (3563/10000)⟩⟩, ⟨.polynomial 73, [59, 32, 1, 46, 2, 57, 45], ⟨67, true, (298967/1000000)⟩⟩, ⟨.polynomial 145, [19, 57, 18, 5, 60, 25, 43], ⟨39, true, (155457/200000)⟩⟩, ⟨.polynomial 146, [38, 52, 24, 58, 2, 26, 19], ⟨359, false, (332143/500000)⟩⟩]
def state72 : List Endpoint := [⟨359, false, (332143/500000)⟩, ⟨39, true, (155457/200000)⟩, ⟨67, true, (298967/1000000)⟩, ⟨56, true, (3563/10000)⟩, ⟨467, true, (197537/1000000)⟩, ⟨47, true, (26879/62500)⟩, ⟨146, true, (309481/1000000)⟩, ⟨349, true, (497919/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨359, false, (332143/500000)⟩, ⟨39, true, (155457/200000)⟩, ⟨67, true, (298967/1000000)⟩, ⟨379, true, (283179/1000000)⟩, ⟨16, true, (87947/250000)⟩, ⟨15, true, (562109/1000000)⟩, ⟨139, true, (85599/200000)⟩, ⟨167, false, (314679/1000000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨157, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 13, 20, 25, 27, 34, 53, 56, 59, 61] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 147, [5, 3, 9, 1, 11, 6, 0], ⟨17, true, (408361/1000000)⟩⟩, ⟨.polynomial 148, [8, 9, 3, 7, 0, 11, 4], ⟨16, false, (337587/1000000)⟩⟩]
def state73 : List Endpoint := [⟨16, false, (337587/1000000)⟩, ⟨17, true, (408361/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  exact false_of_endpoints (index := areaIndex (0,1,6))
    (l := 6) (u := 0) (low := (87947/250000)) (high := (337587/1000000))
    hstate73 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmp
