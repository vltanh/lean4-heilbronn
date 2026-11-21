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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmpm

/-! The scalar contradiction of the BC/FS route Rpmmpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmp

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

def facts : List SFact := [Bracket.fact (3,7,9) true, Bracket.fact (7,8,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-28464175791/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4240098610623/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1190668151/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-75852887/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 6 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-163614333623/7843750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6241643108733/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9231946217051/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((2876094432633/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (3,7,9) true) :=
    Plucker.infer_sound (p := ⟨3,0,6,7,9⟩) ht16
      (by decide : Plucker.infer ⟨3,0,6,7,9⟩ tb16 = some (Bracket.fact (3,7,9) true))
  let tb17 := (Bracket.fact (3,7,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨459, false, (59100493/125500000)⟩, ⟨145, false, (112683/200000)⟩, ⟨379, false, (394654579084111/787512500000000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (2045509348613713/3150050000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (5337138917483/7843750000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (39242521194729/251000000000000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (16756961286813/50200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (14714645813/31250000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (44026856224711/251000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (35551131624233/125500000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (59100493/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((59100493/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (112683/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((112683/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (394654579084111/787512500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((394654579084111/787512500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (2045509348613713/3150050000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((2045509348613713/3150050000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1635618763/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1635618763/1968781250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,7) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((11653351101/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (5337138917483/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((5337138917483/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (39242521194729/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-39242521194729/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (87317/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-87317/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (16756961286813/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-16756961286813/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (14714645813/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-14714645813/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (44026856224711/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-44026856224711/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (35551131624233/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35551131624233/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [[(-1,[345, 139]), (-1,[134, 359]), (1,[349, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(1,[346, 379]), (-1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(1,[356, 379]), (-1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 1 3 5 6 9
def clause : Clause := [[(-1,[356, 19]), (-1,[569, 13]), (-1,[369, 15]), (1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 1 3 5 7 9
def clause : Clause := [[(-1,[357, 129]), (-1,[579, 123]), (-1,[379, 125]), (1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 4 5 8
def clause : Clause := [[(-1,[45, 389]), (-1,[458, 39]), (1,[58, 349]), (-1,[48, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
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
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (9,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(-1,[356, 579]), (1,[357, 569]), (-1,[359, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(1,[357, 679]), (-1,[367, 579]), (-1,[379, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(1,[35, 469]), (-1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (1,[379]), (-1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,2,4,1⟩
def clause : Clause := [[(-1,[25, 145]), (1,[45, 125]), (-1,[15, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (1,[679, 35]), (-1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(1,[36, 379]), (-1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,2,6,7,9⟩
def clause : Clause := [[(1,[236, 379]), (-1,[237, 369]), (-1,[239, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(1,[135, 579]), (-1,[357, 159]), (-1,[359, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(-1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 4 6 0 2 1 7
def clause : Clause := [[(-1,[12, 467]), (-1,[127, 46]), (-1,[17, 246]), (1,[27, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 62, 29], ⟨17, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [6, 37, 25], ⟨357, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [76, 65, 74, 71, 22], ⟨13, true, (110527/1000000)⟩⟩, ⟨.polynomial 3, [77, 47, 0, 61, 21], ⟨123, true, (54409/500000)⟩⟩, ⟨.polynomial 4, [78, 45, 70, 62, 22], ⟨239, true, (12947/100000)⟩⟩, ⟨.polynomial 5, [60, 46, 0, 47, 15], ⟨389, true, (20341/200000)⟩⟩, ⟨.polynomial 6, [54, 45, 53, 47, 12], ⟨349, true, (89697/250000)⟩⟩, ⟨.polynomial 7, [55, 1, 52, 48, 14], ⟨358, true, (93307/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (93307/1000000)⟩, ⟨349, true, (89697/250000)⟩, ⟨389, true, (20341/200000)⟩, ⟨239, true, (12947/100000)⟩, ⟨123, true, (54409/500000)⟩, ⟨13, true, (110527/1000000)⟩, ⟨357, false, (380989/1000000)⟩, ⟨17, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [54, 45, 1, 46, 10], ⟨346, true, (23899/250000)⟩⟩, ⟨.polynomial 9, [53, 47, 52, 49, 13], ⟨356, true, (14089/125000)⟩⟩, ⟨.polynomial 10, [54, 47, 0, 49, 15], ⟨136, true, (19927/200000)⟩⟩, ⟨.polynomial 11, [54, 48, 52, 49, 13], ⟨356, true, (2282/15625)⟩⟩, ⟨.polynomial 12, [81, 47, 75, 60, 18], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 13, [82, 42, 75, 57, 11], ⟨15, true, (298699/1000000)⟩⟩, ⟨.polynomial 13, [83, 43, 76, 58, 27], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 14, [84, 39, 77, 56, 13], ⟨59, true, (298699/1000000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (298699/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨15, true, (298699/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨356, true, (2282/15625)⟩, ⟨136, true, (19927/200000)⟩, ⟨356, true, (14089/125000)⟩, ⟨346, true, (23899/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [88, 60, 2, 12, 24], ⟨13, true, (116813/1000000)⟩⟩, ⟨.polynomial 16, [89, 52, 3, 70, 25], ⟨14, true, (200529/1000000)⟩⟩, ⟨.polynomial 17, [84, 46, 79, 59, 29], ⟨139, true, (122509/1000000)⟩⟩, ⟨.polynomial 18, [7, 80, 45, 2, 56, 5, 24], ⟨16, true, (98211/1000000)⟩⟩, ⟨.polynomial 19, [74, 81, 55, 91, 73, 4, 28], ⟨49, true, (231761/1000000)⟩⟩, ⟨.polynomial 20, [90, 70, 62, 93, 5, 17, 29], ⟨39, true, (88053/500000)⟩⟩, ⟨.polynomial 21, [7, 71, 46, 18, 58, 73, 27], ⟨127, true, (79209/500000)⟩⟩, ⟨.polynomial 22, [5, 11, 3, 71, 88, 67, 41], ⟨146, true, (120889/1000000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (120889/1000000)⟩, ⟨127, true, (79209/500000)⟩, ⟨39, true, (88053/500000)⟩, ⟨49, true, (231761/1000000)⟩, ⟨16, true, (98211/1000000)⟩, ⟨139, true, (122509/1000000)⟩, ⟨14, true, (200529/1000000)⟩, ⟨13, true, (116813/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [11, 18, 56, 2, 88, 65, 31], ⟨58, true, (27973/100000)⟩⟩, ⟨.polynomial 24, [11, 61, 54, 3, 87, 6, 30], ⟨17, true, (36889/250000)⟩⟩, ⟨.polynomial 25, [99, 52, 5, 76, 97, 60, 35], ⟨56, true, (30817/250000)⟩⟩, ⟨.polynomial 26, [100, 56, 80, 89, 99, 60, 41], ⟨257, true, (1041/10000)⟩⟩, ⟨.polynomial 27, [60, 2, 3, 59, 92, 57, 43], ⟨178, true, (19039/200000)⟩⟩, ⟨.polynomial 28, [91, 3, 58], ⟨15, true, (83389/250000)⟩⟩, ⟨.polynomial 29, [3, 89, 57], ⟨58, true, (77317/250000)⟩⟩, ⟨.polynomial 30, [88, 81, 19], ⟨235, true, (20753/62500)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (20753/62500)⟩, ⟨58, true, (77317/250000)⟩, ⟨15, true, (83389/250000)⟩, ⟨178, true, (19039/200000)⟩, ⟨257, true, (1041/10000)⟩, ⟨56, true, (30817/250000)⟩, ⟨17, true, (36889/250000)⟩, ⟨58, true, (27973/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨235, true, (20753/62500)⟩, ⟨58, true, (77317/250000)⟩, ⟨15, true, (83389/250000)⟩, ⟨178, true, (19039/200000)⟩, ⟨257, true, (1041/10000)⟩, ⟨56, true, (30817/250000)⟩, ⟨17, true, (36889/250000)⟩, ⟨146, true, (120889/1000000)⟩, ⟨127, true, (79209/500000)⟩, ⟨139, true, (122509/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨356, true, (2282/15625)⟩, ⟨136, true, (19927/200000)⟩, ⟨346, true, (23899/250000)⟩, ⟨358, true, (93307/1000000)⟩, ⟨357, false, (380989/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (59100493/125500000)⟩, ⟨145, false, (112683/200000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (14714645813/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (35551131624233/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 13, 17, 20, 21, 23, 24, 30, 31, 32, 33, 35, 37, 38, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 73, 76, 77, 79, 80, 81, 82, 84, 85, 87, 88, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 104, 105, 106] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [4, 8, 39], ⟨125, true, (177759/500000)⟩⟩, ⟨.polynomial 32, [22, 11, 40], ⟨137, false, (305533/500000)⟩⟩, ⟨.polynomial 33, [12, 22, 37], ⟨379, false, (12189/25000)⟩⟩, ⟨.polynomial 34, [15, 50, 37], ⟨137, true, (57127/200000)⟩⟩, ⟨.polynomial 35, [43, 40, 7], ⟨158, true, (56239/200000)⟩⟩, ⟨.polynomial 36, [63, 3], ⟨123, true, (22469/200000)⟩⟩, ⟨.polynomial 37, [54, 23], ⟨349, true, (374529/1000000)⟩⟩, ⟨.polynomial 38, [9], ⟨13, true, (83389/250000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (83389/250000)⟩, ⟨349, true, (374529/1000000)⟩, ⟨123, true, (22469/200000)⟩, ⟨158, true, (56239/200000)⟩, ⟨137, true, (57127/200000)⟩, ⟨379, false, (12189/25000)⟩, ⟨137, false, (305533/500000)⟩, ⟨125, true, (177759/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [52], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 40, [58], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [41, 23, 74, 76, 72, 20, 53], ⟨567, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [42, 24, 75, 77, 17, 7, 52], ⟨167, true, (120991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [42, 23, 17, 78, 75, 62, 54], ⟨468, true, (15499/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [41, 60, 73, 79, 14, 27, 49], ⟨568, true, (60111/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [40, 53, 20, 76, 44, 43], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 54, 21, 77, 83, 67, 66], ⟨347, true, (38027/200000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (38027/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨568, true, (60111/500000)⟩, ⟨468, true, (15499/125000)⟩, ⟨167, true, (120991/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [42, 55, 22, 78, 8, 37], ⟨137, false, (582477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [42, 3, 76, 22, 88, 17, 74], ⟨236, true, (29591/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 25, 30, 31, 89, 88, 87], ⟨26, true, (118703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [39, 56, 65, 30, 68, 28], ⟨136, true, (27369/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [40, 57, 66, 31, 10, 37], ⟨456, false, (351651/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 56, 66, 31, 13, 23, 82], ⟨17, true, (105921/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [42, 57, 67, 32, 16, 21, 75], ⟨127, true, (96329/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [6, 11, 70, 3, 75, 67, 66], ⟨456, true, (129033/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (129033/1000000)⟩, ⟨127, true, (96329/500000)⟩, ⟨17, true, (105921/500000)⟩, ⟨456, false, (351651/1000000)⟩, ⟨136, true, (27369/250000)⟩, ⟨26, true, (118703/1000000)⟩, ⟨236, true, (29591/250000)⟩, ⟨137, false, (582477/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [7, 12, 71, 4, 38, 19, 60], ⟨568, true, (123111/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [22, 57, 71, 72, 9, 18], ⟨346, true, (107707/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [23, 58, 72, 73, 36, 74], ⟨356, true, (165267/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [24, 59, 73, 74, 18, 68, 67], ⟨146, false, (205233/500000)⟩⟩, ⟨.polynomial 41, [77, 47], ⟨158, true, (322933/1000000)⟩⟩, ⟨.polynomial 42, [10, 93, 84], ⟨24, true, (304703/1000000)⟩⟩, ⟨.polynomial 43, [94, 89, 17], ⟨48, true, (38749/125000)⟩⟩, ⟨.polynomial 0, [93, 9, 70], ⟨15, true, (198921/500000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (198921/500000)⟩, ⟨48, true, (38749/125000)⟩, ⟨24, true, (304703/1000000)⟩, ⟨158, true, (322933/1000000)⟩, ⟨146, false, (205233/500000)⟩, ⟨356, true, (165267/1000000)⟩, ⟨346, true, (107707/1000000)⟩, ⟨568, true, (123111/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨15, true, (198921/500000)⟩, ⟨48, true, (38749/125000)⟩, ⟨24, true, (304703/1000000)⟩, ⟨158, true, (322933/1000000)⟩, ⟨146, false, (205233/500000)⟩, ⟨356, true, (165267/1000000)⟩, ⟨346, true, (107707/1000000)⟩, ⟨568, true, (123111/1000000)⟩, ⟨456, true, (129033/1000000)⟩, ⟨127, true, (96329/500000)⟩, ⟨17, true, (105921/500000)⟩, ⟨456, false, (351651/1000000)⟩, ⟨136, true, (27369/250000)⟩, ⟨236, true, (29591/250000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨167, true, (120991/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (83389/250000)⟩, ⟨349, true, (374529/1000000)⟩, ⟨257, true, (1041/10000)⟩, ⟨56, true, (30817/250000)⟩, ⟨139, true, (122509/1000000)⟩, ⟨358, true, (93307/1000000)⟩, ⟨357, false, (380989/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (59100493/125500000)⟩, ⟨145, false, (112683/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (14714645813/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 20, 21, 22, 23, 24, 25, 36, 37, 41, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 96, 97, 99, 101, 103] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [22, 61, 7], ⟨58, true, (339379/1000000)⟩⟩, ⟨.polynomial 45, [14, 58, 6], ⟨235, true, (376631/1000000)⟩⟩, ⟨.polynomial 46, [23, 11, 44], ⟨125, true, (194879/500000)⟩⟩, ⟨.polynomial 47, [32, 8, 52], ⟨569, false, (247361/500000)⟩⟩, ⟨.polynomial 48, [16, 54, 19], ⟨137, true, (323467/1000000)⟩⟩, ⟨.polynomial 3, [73, 57, 24, 3, 42], ⟨123, true, (108483/500000)⟩⟩, ⟨.polynomial 49, [72, 29, 25, 57, 36], ⟨39, true, (338139/1000000)⟩⟩, ⟨.polynomial 50, [73, 56, 0, 12, 36], ⟨36, true, (139633/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (139633/1000000)⟩, ⟨39, true, (338139/1000000)⟩, ⟨123, true, (108483/500000)⟩, ⟨137, true, (323467/1000000)⟩, ⟨569, false, (247361/500000)⟩, ⟨125, true, (194879/500000)⟩, ⟨235, true, (376631/1000000)⟩, ⟨58, true, (339379/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [2, 32, 68, 60, 40], ⟨138, true, (112599/1000000)⟩⟩, ⟨.polynomial 52, [64, 0, 62, 61, 27], ⟨358, true, (21761/200000)⟩⟩, ⟨.polynomial 10, [62, 59, 15, 33, 39], ⟨136, true, (56301/500000)⟩⟩, ⟨.polynomial 12, [77, 58, 11, 66, 41], ⟨45, true, (224661/1000000)⟩⟩, ⟨.polynomial 53, [78, 53, 12, 63, 42], ⟨59, true, (46401/125000)⟩⟩, ⟨.polynomial 54, [76, 16, 12, 55, 48], ⟨578, true, (93327/1000000)⟩⟩, ⟨.polynomial 55, [19, 54, 65, 30, 10], ⟨357, true, (43517/250000)⟩⟩, ⟨.polynomial 56, [65, 55, 63, 31, 40], ⟨679, true, (97351/1000000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (97351/1000000)⟩, ⟨357, true, (43517/250000)⟩, ⟨578, true, (93327/1000000)⟩, ⟨59, true, (46401/125000)⟩, ⟨45, true, (224661/1000000)⟩, ⟨136, true, (56301/500000)⟩, ⟨358, true, (21761/200000)⟩, ⟨138, true, (112599/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [9, 57, 78, 67, 49], ⟨139, true, (909/6250)⟩⟩, ⟨.polynomial 21, [2, 73, 57, 11, 65, 14, 46], ⟨127, true, (19271/100000)⟩⟩, ⟨.polynomial 57, [6, 7, 26, 37, 82, 70, 36], ⟨56, true, (92149/500000)⟩⟩, ⟨.polynomial 58, [0, 67, 35, 12, 82, 68, 48], ⟨67, true, (2511/20000)⟩⟩, ⟨.polynomial 59, [17, 84, 20, 78, 87, 28, 24], ⟨25, true, (207683/1000000)⟩⟩, ⟨.polynomial 60, [73, 85, 21, 27, 40, 29, 58], ⟨146, true, (171629/1000000)⟩⟩, ⟨.polynomial 61, [73, 86, 9, 28, 15, 30, 59], ⟨469, true, (169031/1000000)⟩⟩, ⟨.polynomial 26, [25, 65, 82, 86, 90, 69, 59], ⟨257, true, (4291/40000)⟩⟩]
def state10 : List Endpoint := [⟨257, true, (4291/40000)⟩, ⟨469, true, (169031/1000000)⟩, ⟨146, true, (171629/1000000)⟩, ⟨25, true, (207683/1000000)⟩, ⟨67, true, (2511/20000)⟩, ⟨56, true, (92149/500000)⟩, ⟨127, true, (19271/100000)⟩, ⟨139, true, (909/6250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [69, 19, 14, 68, 77, 66, 41], ⟨178, true, (159641/1000000)⟩⟩, ⟨.polynomial 63, [91, 64, 25, 73, 44, 65, 55], ⟨79, true, (21823/100000)⟩⟩, ⟨.polynomial 64, [18, 90, 32], ⟨34, true, (17017/50000)⟩⟩, ⟨.polynomial 29, [8, 88, 34], ⟨58, true, (400409/1000000)⟩⟩, ⟨.polynomial 65, [91, 2, 68], ⟨59, true, (40423/100000)⟩⟩, ⟨.polynomial 31, [5, 11, 71], ⟨125, true, (78597/200000)⟩⟩, ⟨.polynomial 34, [19, 80, 45], ⟨137, true, (326593/1000000)⟩⟩, ⟨.polynomial 66, [81, 80, 15], ⟨379, true, (283351/1000000)⟩⟩]
def state11 : List Endpoint := [⟨379, true, (283351/1000000)⟩, ⟨137, true, (326593/1000000)⟩, ⟨125, true, (78597/200000)⟩, ⟨59, true, (40423/100000)⟩, ⟨58, true, (400409/1000000)⟩, ⟨34, true, (17017/50000)⟩, ⟨79, true, (21823/100000)⟩, ⟨178, true, (159641/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [74, 18, 7], ⟨158, true, (21623/62500)⟩⟩, ⟨.polynomial 67, [49, 73, 17], ⟨569, true, (29229/100000)⟩⟩, ⟨.polynomial 68, [39, 45], ⟨346, true, (108457/1000000)⟩⟩, ⟨.polynomial 38, [35], ⟨13, true, (198921/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [74, 1, 100, 28, 99, 21, 82], ⟨567, true, (102123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [75, 2, 101, 29, 47, 6, 81], ⟨167, true, (16861/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 43, 19, 30, 39, 91, 83], ⟨468, true, (66957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [53, 89, 19, 31, 11, 29, 25], ⟨568, true, (27109/200000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (27109/200000)⟩, ⟨468, true, (66957/500000)⟩, ⟨167, true, (16861/125000)⟩, ⟨567, true, (102123/1000000)⟩, ⟨13, true, (198921/500000)⟩, ⟨346, true, (108457/1000000)⟩, ⟨569, true, (29229/100000)⟩, ⟨158, true, (21623/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [75, 82, 50, 103, 13, 95, 94], ⟨347, true, (6193/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [76, 83, 51, 104, 5, 71], ⟨137, false, (286709/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [77, 84, 52, 105, 35, 71, 25], ⟨379, false, (236319/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [78, 85, 53, 106, 107, 51, 21], ⟨467, true, (23129/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [79, 86, 54, 107, 16, 11], ⟨578, true, (26293/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 5, 106, 26, 113, 43, 105], ⟨236, true, (61547/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 24, 35, 11, 114, 48, 113], ⟨26, true, (63031/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [76, 13, 96, 52, 99, 30], ⟨136, true, (23527/200000)⟩⟩]
def state13 : List Endpoint := [⟨136, true, (23527/200000)⟩, ⟨26, true, (63031/500000)⟩, ⟨236, true, (61547/500000)⟩, ⟨578, true, (26293/250000)⟩, ⟨467, true, (23129/200000)⟩, ⟨379, false, (236319/500000)⟩, ⟨137, false, (286709/500000)⟩, ⟨347, true, (6193/31250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨136, true, (23527/200000)⟩, ⟨26, true, (63031/500000)⟩, ⟨236, true, (61547/500000)⟩, ⟨578, true, (26293/250000)⟩, ⟨467, true, (23129/200000)⟩, ⟨379, false, (236319/500000)⟩, ⟨137, false, (286709/500000)⟩, ⟨347, true, (6193/31250)⟩, ⟨468, true, (66957/500000)⟩, ⟨167, true, (16861/125000)⟩, ⟨567, true, (102123/1000000)⟩, ⟨13, true, (198921/500000)⟩, ⟨569, true, (29229/100000)⟩, ⟨158, true, (21623/62500)⟩, ⟨379, true, (283351/1000000)⟩, ⟨125, true, (78597/200000)⟩, ⟨59, true, (40423/100000)⟩, ⟨34, true, (17017/50000)⟩, ⟨178, true, (159641/1000000)⟩, ⟨257, true, (4291/40000)⟩, ⟨469, true, (169031/1000000)⟩, ⟨25, true, (207683/1000000)⟩, ⟨56, true, (92149/500000)⟩, ⟨139, true, (909/6250)⟩, ⟨679, true, (97351/1000000)⟩, ⟨357, true, (43517/250000)⟩, ⟨358, true, (21761/200000)⟩, ⟨123, true, (108483/500000)⟩, ⟨569, false, (247361/500000)⟩, ⟨15, true, (198921/500000)⟩, ⟨356, true, (165267/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨349, true, (374529/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (59100493/125500000)⟩, ⟨145, false, (112683/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (14714645813/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 23, 24, 25, 27, 29, 31, 32, 33, 38, 42, 44, 48, 53, 62, 65, 66, 68, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [38, 12, 56, 30, 32, 36], ⟨456, false, (348741/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [39, 49, 15, 26, 12, 30, 70], ⟨17, true, (245363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [40, 50, 16, 27, 29, 17, 65], ⟨127, true, (44239/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [9, 12, 60, 3, 65, 58, 57], ⟨456, true, (65171/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [10, 13, 61, 4, 30, 17, 7], ⟨568, true, (3627/25000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [10, 29, 61, 62, 12, 39], ⟨346, true, (112689/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [11, 30, 62, 63, 31, 64], ⟨356, true, (170807/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [12, 31, 63, 64, 40, 59, 58], ⟨146, false, (200331/500000)⟩⟩]
def state14 : List Endpoint := [⟨146, false, (200331/500000)⟩, ⟨356, true, (170807/1000000)⟩, ⟨346, true, (112689/1000000)⟩, ⟨568, true, (3627/25000)⟩, ⟨456, true, (65171/500000)⟩, ⟨127, true, (44239/200000)⟩, ⟨17, true, (245363/1000000)⟩, ⟨456, false, (348741/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [45, 58, 60, 62, 25, 81, 19], ⟨37, true, (381083/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [37, 33, 57, 19, 2, 67], ⟨357, true, (21921/125000)⟩⟩, ⟨.polynomial 42, [11, 81, 75], ⟨24, true, (156031/500000)⟩⟩, ⟨.polynomial 43, [82, 79, 19], ⟨48, true, (159957/500000)⟩⟩, ⟨.polynomial 0, [82, 10, 62], ⟨15, true, (431363/1000000)⟩⟩, ⟨.polynomial 44, [35, 81, 8], ⟨58, true, (211189/500000)⟩⟩, ⟨.polynomial 45, [16, 78, 7], ⟨235, true, (386901/1000000)⟩⟩, ⟨.polynomial 69, [80, 79, 11], ⟨245, true, (158171/500000)⟩⟩]
def state15 : List Endpoint := [⟨245, true, (158171/500000)⟩, ⟨235, true, (386901/1000000)⟩, ⟨58, true, (211189/500000)⟩, ⟨15, true, (431363/1000000)⟩, ⟨48, true, (159957/500000)⟩, ⟨24, true, (156031/500000)⟩, ⟨357, true, (21921/125000)⟩, ⟨37, true, (381083/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [35, 13, 66], ⟨125, true, (42147/100000)⟩⟩, ⟨.polynomial 70, [11, 73, 37], ⟨349, true, (1171/3125)⟩⟩, ⟨.polynomial 47, [56, 11, 74], ⟨569, false, (244591/500000)⟩⟩, ⟨.polynomial 48, [19, 76, 28], ⟨137, true, (345523/1000000)⟩⟩, ⟨.polynomial 71, [70, 23, 38], ⟨158, true, (357813/1000000)⟩⟩, ⟨.polynomial 3, [96, 80, 32, 6, 66], ⟨123, true, (249251/1000000)⟩⟩, ⟨.polynomial 72, [33, 48, 94, 81, 67], ⟨138, true, (123023/1000000)⟩⟩, ⟨.polynomial 49, [96, 46, 34, 81, 62], ⟨39, true, (201449/500000)⟩⟩]
def state16 : List Endpoint := [⟨39, true, (201449/500000)⟩, ⟨138, true, (123023/1000000)⟩, ⟨123, true, (249251/1000000)⟩, ⟨158, true, (357813/1000000)⟩, ⟨137, true, (345523/1000000)⟩, ⟨569, false, (244591/500000)⟩, ⟨349, true, (1171/3125)⟩, ⟨125, true, (42147/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [97, 80, 0, 17, 62], ⟨36, true, (156811/1000000)⟩⟩, ⟨.polynomial 52, [87, 2, 85, 84, 58], ⟨358, true, (11059/100000)⟩⟩, ⟨.polynomial 8, [33, 82, 8, 83, 31], ⟨346, true, (112727/1000000)⟩⟩, ⟨.polynomial 10, [86, 83, 20, 50, 65], ⟨136, true, (23741/200000)⟩⟩, ⟨.polynomial 11, [18, 84, 86, 85, 33], ⟨356, true, (171063/1000000)⟩⟩, ⟨.polynomial 73, [50, 84, 16, 13, 69], ⟨45, true, (233999/1000000)⟩⟩, ⟨.polynomial 54, [100, 9, 16, 80, 73], ⟨578, true, (109937/1000000)⟩⟩, ⟨.polynomial 55, [2, 79, 89, 41, 12], ⟨357, true, (88701/500000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (88701/500000)⟩, ⟨578, true, (109937/1000000)⟩, ⟨45, true, (233999/1000000)⟩, ⟨356, true, (171063/1000000)⟩, ⟨136, true, (23741/200000)⟩, ⟨346, true, (112727/1000000)⟩, ⟨358, true, (11059/100000)⟩, ⟨36, true, (156811/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨357, true, (88701/500000)⟩, ⟨578, true, (109937/1000000)⟩, ⟨45, true, (233999/1000000)⟩, ⟨356, true, (171063/1000000)⟩, ⟨136, true, (23741/200000)⟩, ⟨346, true, (112727/1000000)⟩, ⟨358, true, (11059/100000)⟩, ⟨36, true, (156811/1000000)⟩, ⟨39, true, (201449/500000)⟩, ⟨123, true, (249251/1000000)⟩, ⟨137, true, (345523/1000000)⟩, ⟨125, true, (42147/100000)⟩, ⟨15, true, (431363/1000000)⟩, ⟨48, true, (159957/500000)⟩, ⟨24, true, (156031/500000)⟩, ⟨37, true, (381083/1000000)⟩, ⟨146, false, (200331/500000)⟩, ⟨568, true, (3627/25000)⟩, ⟨456, true, (65171/500000)⟩, ⟨127, true, (44239/200000)⟩, ⟨17, true, (245363/1000000)⟩, ⟨456, false, (348741/1000000)⟩, ⟨26, true, (63031/500000)⟩, ⟨236, true, (61547/500000)⟩, ⟨467, true, (23129/200000)⟩, ⟨137, false, (286709/500000)⟩, ⟨167, true, (16861/125000)⟩, ⟨567, true, (102123/1000000)⟩, ⟨13, true, (198921/500000)⟩, ⟨379, true, (283351/1000000)⟩, ⟨59, true, (40423/100000)⟩, ⟨56, true, (92149/500000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (112683/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (14714645813/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 19, 20, 21, 23, 24, 27, 28, 29, 30, 31, 33, 34, 36, 38, 41, 42, 43, 46, 48, 54, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 74, [28, 48, 67, 57, 42], ⟨139, true, (38463/250000)⟩⟩, ⟨.polynomial 75, [60, 47, 0, 51, 26], ⟨149, true, (1197/12500)⟩⟩, ⟨.polynomial 17, [10, 50, 69, 58, 42], ⟨139, true, (30913/200000)⟩⟩, ⟨.polynomial 76, [58, 33, 32, 34, 57, 71, 47], ⟨679, true, (112337/1000000)⟩⟩, ⟨.polynomial 77, [64, 24, 57, 19, 63, 72, 42], ⟨47, true, (202201/1000000)⟩⟩, ⟨.polynomial 78, [62, 27, 17, 28, 33, 67, 49], ⟨126, true, (202607/1000000)⟩⟩, ⟨.polynomial 79, [20, 10, 69, 34, 75, 15, 40], ⟨26, true, (33711/250000)⟩⟩, ⟨.polynomial 57, [9, 11, 25, 35, 76, 64, 41], ⟨56, true, (49991/250000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (49991/250000)⟩, ⟨26, true, (33711/250000)⟩, ⟨126, true, (202607/1000000)⟩, ⟨47, true, (202201/1000000)⟩, ⟨679, true, (112337/1000000)⟩, ⟨139, true, (30913/200000)⟩, ⟨149, true, (1197/12500)⟩, ⟨139, true, (38463/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 80, [77, 18, 32, 36, 3, 12, 42], ⟨67, true, (14167/100000)⟩⟩, ⟨.polynomial 59, [20, 78, 21, 72, 81, 27, 25], ⟨25, true, (22821/100000)⟩⟩, ⟨.polynomial 60, [67, 79, 22, 15, 38, 28, 54], ⟨146, true, (188277/1000000)⟩⟩, ⟨.polynomial 61, [67, 80, 41, 16, 19, 29, 55], ⟨469, true, (185539/1000000)⟩⟩, ⟨.polynomial 26, [26, 61, 76, 80, 84, 64, 55], ⟨257, true, (13523/125000)⟩⟩, ⟨.polynomial 62, [64, 23, 19, 63, 71, 62, 46], ⟨178, true, (166887/1000000)⟩⟩, ⟨.polynomial 63, [85, 60, 26, 43, 42, 61, 52], ⟨79, true, (237863/1000000)⟩⟩, ⟨.polynomial 81, [8, 84, 78], ⟨24, true, (80211/250000)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (80211/250000)⟩, ⟨79, true, (237863/1000000)⟩, ⟨178, true, (166887/1000000)⟩, ⟨257, true, (13523/125000)⟩, ⟨469, true, (185539/1000000)⟩, ⟨146, true, (188277/1000000)⟩, ⟨25, true, (22821/100000)⟩, ⟨67, true, (14167/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [23, 85, 21], ⟨34, true, (181269/500000)⟩⟩, ⟨.polynomial 82, [24, 8, 72], ⟨37, true, (391481/1000000)⟩⟩, ⟨.polynomial 29, [10, 84, 35], ⟨58, true, (109511/250000)⟩⟩, ⟨.polynomial 65, [87, 4, 66], ⟨59, true, (423863/1000000)⟩⟩, ⟨.polynomial 30, [43, 82, 23], ⟨235, true, (387157/1000000)⟩⟩, ⟨.polynomial 83, [84, 15, 10], ⟨124, true, (120971/250000)⟩⟩, ⟨.polynomial 31, [9, 41, 71], ⟨125, true, (422379/1000000)⟩⟩, ⟨.polynomial 84, [28, 77, 11], ⟨349, true, (195633/500000)⟩⟩]
def state20 : List Endpoint := [⟨349, true, (195633/500000)⟩, ⟨125, true, (422379/1000000)⟩, ⟨124, true, (120971/250000)⟩, ⟨235, true, (387157/1000000)⟩, ⟨59, true, (423863/1000000)⟩, ⟨58, true, (109511/250000)⟩, ⟨37, true, (391481/1000000)⟩, ⟨34, true, (181269/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 85, [27, 61, 78], ⟨569, false, (244463/500000)⟩⟩, ⟨.polynomial 34, [29, 80, 51], ⟨137, true, (346593/1000000)⟩⟩, ⟨.polynomial 66, [81, 80, 22], ⟨379, true, (298337/1000000)⟩⟩, ⟨.polynomial 35, [76, 28, 13], ⟨158, true, (11557/31250)⟩⟩, ⟨.polynomial 67, [55, 75, 24], ⟨569, true, (15373/50000)⟩⟩, ⟨.polynomial 68, [32, 50], ⟨346, true, (112747/1000000)⟩⟩, ⟨.polynomial 38, [42], ⟨13, true, (431363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 1, 100, 38, 99, 31, 83], ⟨567, true, (102499/1000000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (102499/1000000)⟩, ⟨13, true, (431363/1000000)⟩, ⟨346, true, (112747/1000000)⟩, ⟨569, true, (15373/50000)⟩, ⟨158, true, (11557/31250)⟩, ⟨379, true, (298337/1000000)⟩, ⟨137, true, (346593/1000000)⟩, ⟨569, false, (244463/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [77, 2, 101, 39, 52, 6, 82], ⟨167, true, (142329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 36, 25, 40, 46, 91, 84], ⟨468, true, (68643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [66, 89, 25, 41, 15, 40, 35], ⟨568, true, (1523/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [77, 84, 55, 103, 18, 95, 94], ⟨347, true, (25163/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [78, 85, 56, 104, 5, 74], ⟨137, false, (113739/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [79, 86, 57, 105, 45, 74, 34], ⟨379, false, (462227/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [80, 87, 58, 106, 19, 10], ⟨578, true, (113837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 4, 105, 31, 112, 18, 104], ⟨236, true, (124211/1000000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (124211/1000000)⟩, ⟨578, true, (113837/1000000)⟩, ⟨379, false, (462227/1000000)⟩, ⟨137, false, (113739/200000)⟩, ⟨347, true, (25163/125000)⟩, ⟨568, true, (1523/10000)⟩, ⟨468, true, (68643/500000)⟩, ⟨167, true, (142329/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨236, true, (124211/1000000)⟩, ⟨578, true, (113837/1000000)⟩, ⟨379, false, (462227/1000000)⟩, ⟨137, false, (113739/200000)⟩, ⟨347, true, (25163/125000)⟩, ⟨468, true, (68643/500000)⟩, ⟨167, true, (142329/1000000)⟩, ⟨567, true, (102499/1000000)⟩, ⟨13, true, (431363/1000000)⟩, ⟨569, true, (15373/50000)⟩, ⟨158, true, (11557/31250)⟩, ⟨379, true, (298337/1000000)⟩, ⟨569, false, (244463/500000)⟩, ⟨349, true, (195633/500000)⟩, ⟨125, true, (422379/1000000)⟩, ⟨124, true, (120971/250000)⟩, ⟨59, true, (423863/1000000)⟩, ⟨37, true, (391481/1000000)⟩, ⟨34, true, (181269/500000)⟩, ⟨24, true, (80211/250000)⟩, ⟨178, true, (166887/1000000)⟩, ⟨257, true, (13523/125000)⟩, ⟨469, true, (185539/1000000)⟩, ⟨25, true, (22821/100000)⟩, ⟨56, true, (49991/250000)⟩, ⟨26, true, (33711/250000)⟩, ⟨679, true, (112337/1000000)⟩, ⟨139, true, (30913/200000)⟩, ⟨149, true, (1197/12500)⟩, ⟨357, true, (88701/500000)⟩, ⟨356, true, (171063/1000000)⟩, ⟨358, true, (11059/100000)⟩, ⟨39, true, (201449/500000)⟩, ⟨123, true, (249251/1000000)⟩, ⟨15, true, (431363/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (112683/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 24, 26, 27, 28, 30, 32, 33, 36, 37, 38, 40, 43, 46, 48, 49, 52, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [39, 9, 56, 30, 59, 27], ⟨136, true, (30207/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 50, 12, 30, 9, 35, 69], ⟨17, true, (268851/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [41, 51, 13, 31, 35, 16, 65], ⟨127, true, (242799/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [6, 9, 60, 2, 65, 58, 57], ⟨456, true, (131051/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [7, 10, 61, 3, 35, 14, 5], ⟨568, true, (153673/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [7, 31, 61, 62, 22, 37], ⟨36, true, (39957/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [8, 32, 62, 63, 10, 19], ⟨346, true, (14903/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [9, 33, 63, 64, 36, 65], ⟨356, true, (7013/40000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (7013/40000)⟩, ⟨346, true, (14903/125000)⟩, ⟨36, true, (39957/250000)⟩, ⟨568, true, (153673/1000000)⟩, ⟨456, true, (131051/1000000)⟩, ⟨127, true, (242799/1000000)⟩, ⟨17, true, (268851/1000000)⟩, ⟨136, true, (30207/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [10, 34, 64, 65, 44, 60, 36], ⟨146, false, (98223/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 60, 61, 63, 27, 81, 17], ⟨37, true, (200743/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [22, 36, 59, 17, 2, 68], ⟨357, true, (4471/25000)⟩⟩, ⟨.polynomial 86, [5, 35, 3], ⟨35, true, (535117/1000000)⟩⟩, ⟨.polynomial 43, [82, 79, 17], ⟨48, true, (161643/500000)⟩⟩, ⟨.polynomial 0, [82, 11, 64], ⟨15, true, (454851/1000000)⟩⟩, ⟨.polynomial 44, [38, 81, 9], ⟨58, true, (446637/1000000)⟩⟩, ⟨.polynomial 45, [15, 79, 7], ⟨235, true, (49067/125000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (49067/125000)⟩, ⟨58, true, (446637/1000000)⟩, ⟨15, true, (454851/1000000)⟩, ⟨48, true, (161643/500000)⟩, ⟨35, true, (535117/1000000)⟩, ⟨357, true, (4471/25000)⟩, ⟨37, true, (200743/500000)⟩, ⟨146, false, (98223/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 69, [81, 80, 12], ⟨245, true, (317051/1000000)⟩⟩, ⟨.polynomial 46, [38, 14, 68], ⟨125, true, (443983/1000000)⟩⟩, ⟨.polynomial 70, [11, 74, 40], ⟨349, true, (397763/1000000)⟩⟩, ⟨.polynomial 47, [58, 11, 75], ⟨569, false, (60583/125000)⟩⟩, ⟨.polynomial 48, [19, 77, 26], ⟨137, true, (356157/1000000)⟩⟩, ⟨.polynomial 71, [72, 22, 41], ⟨158, true, (93431/250000)⟩⟩, ⟨.polynomial 3, [96, 81, 30, 6, 68], ⟨123, true, (266821/1000000)⟩⟩, ⟨.polynomial 72, [31, 54, 94, 82, 69], ⟨138, true, (64031/500000)⟩⟩]
def state25 : List Endpoint := [⟨138, true, (64031/500000)⟩, ⟨123, true, (266821/1000000)⟩, ⟨158, true, (93431/250000)⟩, ⟨137, true, (356157/1000000)⟩, ⟨569, false, (60583/125000)⟩, ⟨349, true, (397763/1000000)⟩, ⟨125, true, (443983/1000000)⟩, ⟨245, true, (317051/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [12, 51, 32, 82, 64], ⟨39, true, (217957/500000)⟩⟩, ⟨.polynomial 87, [15, 81, 0, 82, 27], ⟨36, true, (42121/250000)⟩⟩, ⟨.polynomial 52, [88, 2, 86, 85, 62], ⟨358, true, (55727/500000)⟩⟩, ⟨.polynomial 8, [31, 83, 8, 84, 29], ⟨346, true, (30133/250000)⟩⟩, ⟨.polynomial 10, [87, 84, 20, 55, 67], ⟨136, true, (121703/1000000)⟩⟩, ⟨.polynomial 11, [18, 85, 87, 86, 31], ⟨356, true, (35123/200000)⟩⟩, ⟨.polynomial 73, [53, 85, 16, 13, 71], ⟨45, true, (10009/40000)⟩⟩, ⟨.polynomial 54, [100, 9, 16, 82, 75], ⟨578, true, (57799/500000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (57799/500000)⟩, ⟨45, true, (10009/40000)⟩, ⟨356, true, (35123/200000)⟩, ⟨136, true, (121703/1000000)⟩, ⟨346, true, (30133/250000)⟩, ⟨358, true, (55727/500000)⟩, ⟨36, true, (42121/250000)⟩, ⟨39, true, (217957/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨578, true, (57799/500000)⟩, ⟨45, true, (10009/40000)⟩, ⟨356, true, (35123/200000)⟩, ⟨136, true, (121703/1000000)⟩, ⟨346, true, (30133/250000)⟩, ⟨358, true, (55727/500000)⟩, ⟨36, true, (42121/250000)⟩, ⟨39, true, (217957/500000)⟩, ⟨123, true, (266821/1000000)⟩, ⟨137, true, (356157/1000000)⟩, ⟨569, false, (60583/125000)⟩, ⟨125, true, (443983/1000000)⟩, ⟨15, true, (454851/1000000)⟩, ⟨48, true, (161643/500000)⟩, ⟨35, true, (535117/1000000)⟩, ⟨146, false, (98223/250000)⟩, ⟨568, true, (153673/1000000)⟩, ⟨456, true, (131051/1000000)⟩, ⟨127, true, (242799/1000000)⟩, ⟨17, true, (268851/1000000)⟩, ⟨236, true, (124211/1000000)⟩, ⟨137, false, (113739/200000)⟩, ⟨567, true, (102499/1000000)⟩, ⟨13, true, (431363/1000000)⟩, ⟨379, true, (298337/1000000)⟩, ⟨124, true, (120971/250000)⟩, ⟨59, true, (423863/1000000)⟩, ⟨24, true, (80211/250000)⟩, ⟨56, true, (49991/250000)⟩, ⟨26, true, (33711/250000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (87317/200000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 18, 19, 20, 23, 27, 28, 29, 30, 32, 35, 39, 40, 43, 47, 48, 51, 56, 57, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [2, 43, 52, 22, 10], ⟨357, true, (45117/250000)⟩⟩, ⟨.polynomial 74, [24, 45, 63, 54, 39], ⟨139, true, (9911/62500)⟩⟩, ⟨.polynomial 75, [57, 44, 0, 48, 23], ⟨149, true, (6083/62500)⟩⟩, ⟨.polynomial 17, [10, 47, 65, 55, 39], ⟨139, true, (159217/1000000)⟩⟩, ⟨.polynomial 88, [7, 67, 55, 16, 13, 32, 44], ⟨167, true, (35607/250000)⟩⟩, ⟨.polynomial 76, [56, 31, 29, 33, 55, 68, 45], ⟨679, true, (15363/125000)⟩⟩, ⟨.polynomial 78, [59, 35, 18, 26, 29, 64, 46], ⟨126, true, (54249/250000)⟩⟩, ⟨.polynomial 79, [34, 10, 66, 30, 71, 15, 38], ⟨26, true, (72107/500000)⟩⟩]
def state27 : List Endpoint := [⟨26, true, (72107/500000)⟩, ⟨126, true, (54249/250000)⟩, ⟨679, true, (15363/125000)⟩, ⟨167, true, (35607/250000)⟩, ⟨139, true, (159217/1000000)⟩, ⟨149, true, (6083/62500)⟩, ⟨139, true, (9911/62500)⟩, ⟨357, true, (45117/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [9, 11, 25, 31, 72, 61, 39], ⟨56, true, (2627/12500)⟩⟩, ⟨.polynomial 58, [0, 33, 31, 16, 72, 59, 42], ⟨67, true, (15409/100000)⟩⟩, ⟨.polynomial 59, [21, 74, 22, 69, 75, 27, 25], ⟨25, true, (12189/50000)⟩⟩, ⟨.polynomial 60, [64, 75, 23, 15, 34, 28, 51], ⟨146, true, (100341/500000)⟩⟩, ⟨.polynomial 61, [64, 76, 38, 16, 19, 29, 52], ⟨469, true, (197101/1000000)⟩⟩, ⟨.polynomial 26, [40, 58, 38, 76, 78, 61, 52], ⟨257, true, (27719/250000)⟩⟩, ⟨.polynomial 63, [28, 56, 26, 38, 37, 57, 48], ⟨79, true, (32171/125000)⟩⟩, ⟨.polynomial 81, [7, 79, 74], ⟨24, true, (165107/500000)⟩⟩]
def state28 : List Endpoint := [⟨24, true, (165107/500000)⟩, ⟨79, true, (32171/125000)⟩, ⟨257, true, (27719/250000)⟩, ⟨469, true, (197101/1000000)⟩, ⟨146, true, (100341/500000)⟩, ⟨25, true, (12189/50000)⟩, ⟨67, true, (15409/100000)⟩, ⟨56, true, (2627/12500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 64, [22, 80, 20], ⟨34, true, (5969/15625)⟩⟩, ⟨.polynomial 89, [23, 8, 19], ⟨35, true, (554259/1000000)⟩⟩, ⟨.polynomial 82, [24, 8, 69], ⟨37, true, (207787/500000)⟩⟩, ⟨.polynomial 29, [10, 80, 35], ⟨58, true, (456833/1000000)⟩⟩, ⟨.polynomial 65, [83, 5, 63], ⟨59, true, (55421/125000)⟩⟩, ⟨.polynomial 30, [41, 79, 23], ⟨235, true, (196413/500000)⟩⟩, ⟨.polynomial 83, [81, 15, 10], ⟨124, true, (255339/500000)⟩⟩, ⟨.polynomial 31, [9, 41, 68], ⟨125, true, (17867/40000)⟩⟩]
def state29 : List Endpoint := [⟨125, true, (17867/40000)⟩, ⟨124, true, (255339/500000)⟩, ⟨235, true, (196413/500000)⟩, ⟨59, true, (55421/125000)⟩, ⟨58, true, (456833/1000000)⟩, ⟨37, true, (207787/500000)⟩, ⟨35, true, (554259/1000000)⟩, ⟨34, true, (5969/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 90, [28, 27, 12], ⟨134, true, (442917/1000000)⟩⟩, ⟨.polynomial 84, [29, 75, 12], ⟨349, true, (410633/1000000)⟩⟩, ⟨.polynomial 85, [28, 59, 76], ⟨569, false, (242187/500000)⟩⟩, ⟨.polynomial 34, [30, 78, 22], ⟨137, true, (357131/1000000)⟩⟩, ⟨.polynomial 66, [79, 78, 22], ⟨379, true, (38613/125000)⟩⟩, ⟨.polynomial 67, [51, 72, 23], ⟨569, true, (318403/1000000)⟩⟩, ⟨.polynomial 38, [42], ⟨13, true, (454851/1000000)⟩⟩, ⟨.polynomial 39, [6], ⟨145, false, (557083/1000000)⟩⟩]
def state30 : List Endpoint := [⟨145, false, (557083/1000000)⟩, ⟨13, true, (454851/1000000)⟩, ⟨569, true, (318403/1000000)⟩, ⟨379, true, (38613/125000)⟩, ⟨137, true, (357131/1000000)⟩, ⟨569, false, (242187/500000)⟩, ⟨349, true, (410633/1000000)⟩, ⟨134, true, (442917/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 36, 96, 38, 95, 31, 80], ⟨567, true, (25711/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [74, 37, 97, 39, 52, 5, 79], ⟨167, true, (148377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 36, 25, 40, 47, 88, 81], ⟨468, true, (6957/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [65, 86, 25, 41, 15, 40, 35], ⟨568, true, (78439/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 81, 55, 99, 28, 94, 29], ⟨267, true, (117689/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [75, 82, 56, 100, 20, 93, 12], ⟨347, true, (204941/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [76, 83, 57, 101, 7, 72], ⟨137, false, (113077/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [77, 84, 58, 102, 46, 72, 35], ⟨379, false, (456919/1000000)⟩⟩]
def state31 : List Endpoint := [⟨379, false, (456919/1000000)⟩, ⟨137, false, (113077/200000)⟩, ⟨347, true, (204941/1000000)⟩, ⟨267, true, (117689/1000000)⟩, ⟨568, true, (78439/500000)⟩, ⟨468, true, (6957/50000)⟩, ⟨167, true, (148377/1000000)⟩, ⟨567, true, (25711/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨379, false, (456919/1000000)⟩, ⟨137, false, (113077/200000)⟩, ⟨347, true, (204941/1000000)⟩, ⟨267, true, (117689/1000000)⟩, ⟨568, true, (78439/500000)⟩, ⟨468, true, (6957/50000)⟩, ⟨167, true, (148377/1000000)⟩, ⟨567, true, (25711/250000)⟩, ⟨145, false, (557083/1000000)⟩, ⟨13, true, (454851/1000000)⟩, ⟨569, true, (318403/1000000)⟩, ⟨379, true, (38613/125000)⟩, ⟨569, false, (242187/500000)⟩, ⟨349, true, (410633/1000000)⟩, ⟨125, true, (17867/40000)⟩, ⟨124, true, (255339/500000)⟩, ⟨235, true, (196413/500000)⟩, ⟨59, true, (55421/125000)⟩, ⟨37, true, (207787/500000)⟩, ⟨35, true, (554259/1000000)⟩, ⟨34, true, (5969/15625)⟩, ⟨24, true, (165107/500000)⟩, ⟨257, true, (27719/250000)⟩, ⟨469, true, (197101/1000000)⟩, ⟨146, true, (100341/500000)⟩, ⟨25, true, (12189/50000)⟩, ⟨56, true, (2627/12500)⟩, ⟨26, true, (72107/500000)⟩, ⟨679, true, (15363/125000)⟩, ⟨139, true, (159217/1000000)⟩, ⟨149, true, (6083/62500)⟩, ⟨357, true, (45117/250000)⟩, ⟨356, true, (35123/200000)⟩, ⟨39, true, (217957/500000)⟩, ⟨123, true, (266821/1000000)⟩, ⟨15, true, (454851/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 34, 36, 37, 39, 42, 47, 48, 52, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [42, 4, 65, 26, 70, 16, 64], ⟨236, true, (31203/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [39, 11, 56, 33, 59, 30], ⟨136, true, (122847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 50, 13, 33, 11, 37, 68], ⟨17, true, (35767/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [41, 51, 14, 34, 37, 17, 64], ⟨127, true, (259559/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [5, 10, 60, 2, 64, 58, 57], ⟨456, true, (329/2500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [5, 33, 60, 61, 23, 38], ⟨36, true, (173309/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [6, 34, 61, 62, 8, 19], ⟨346, true, (31323/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [7, 35, 62, 63, 38, 64], ⟨356, true, (88993/500000)⟩⟩]
def state32 : List Endpoint := [⟨356, true, (88993/500000)⟩, ⟨346, true, (31323/250000)⟩, ⟨36, true, (173309/1000000)⟩, ⟨456, true, (329/2500)⟩, ⟨127, true, (259559/1000000)⟩, ⟨17, true, (35767/125000)⟩, ⟨136, true, (122847/1000000)⟩, ⟨236, true, (31203/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [8, 36, 63, 64, 44, 59, 38], ⟨146, false, (388761/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 59, 60, 62, 29, 28, 18], ⟨37, true, (422929/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [22, 38, 58, 17, 2, 67], ⟨357, true, (7261/40000)⟩⟩, ⟨.polynomial 86, [5, 37, 3], ⟨35, true, (112291/200000)⟩⟩, ⟨.polynomial 43, [80, 77, 17], ⟨48, true, (16257/50000)⟩⟩, ⟨.polynomial 0, [80, 10, 63], ⟨15, true, (59017/125000)⟩⟩, ⟨.polynomial 45, [13, 76, 6], ⟨235, true, (197899/500000)⟩⟩, ⟨.polynomial 91, [14, 18, 71], ⟨237, true, (335501/1000000)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (335501/1000000)⟩, ⟨235, true, (197899/500000)⟩, ⟨15, true, (59017/125000)⟩, ⟨48, true, (16257/50000)⟩, ⟨35, true, (112291/200000)⟩, ⟨357, true, (7261/40000)⟩, ⟨37, true, (422929/1000000)⟩, ⟨146, false, (388761/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 69, [79, 78, 11], ⟨245, true, (397/1250)⟩⟩, ⟨.polynomial 46, [39, 13, 67], ⟨125, true, (92687/200000)⟩⟩, ⟨.polynomial 92, [11, 16, 42], ⟨134, true, (448821/1000000)⟩⟩, ⟨.polynomial 70, [12, 74, 42], ⟨349, true, (415393/1000000)⟩⟩, ⟨.polynomial 47, [58, 12, 75], ⟨569, false, (482003/1000000)⟩⟩, ⟨.polynomial 48, [19, 77, 27], ⟨137, true, (5691/15625)⟩⟩, ⟨.polynomial 3, [92, 80, 31, 7, 67], ⟨123, true, (279033/1000000)⟩⟩, ⟨.polynomial 49, [11, 52, 32, 80, 62], ⟨39, true, (57767/125000)⟩⟩]
def state34 : List Endpoint := [⟨39, true, (57767/125000)⟩, ⟨123, true, (279033/1000000)⟩, ⟨137, true, (5691/15625)⟩, ⟨569, false, (482003/1000000)⟩, ⟨349, true, (415393/1000000)⟩, ⟨134, true, (448821/1000000)⟩, ⟨125, true, (92687/200000)⟩, ⟨245, true, (397/1250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 87, [14, 79, 0, 80, 24], ⟨36, true, (180143/1000000)⟩⟩, ⟨.polynomial 93, [10, 54, 2, 82, 64], ⟨239, true, (292833/1000000)⟩⟩, ⟨.polynomial 94, [10, 81, 0, 82, 26], ⟨236, true, (127889/1000000)⟩⟩, ⟨.polynomial 8, [29, 82, 7, 83, 27], ⟨346, true, (126261/1000000)⟩⟩, ⟨.polynomial 10, [86, 83, 20, 57, 66], ⟨136, true, (123349/1000000)⟩⟩, ⟨.polynomial 11, [18, 84, 86, 85, 29], ⟨356, true, (178201/1000000)⟩⟩, ⟨.polynomial 73, [55, 84, 16, 13, 70], ⟨45, true, (131181/500000)⟩⟩, ⟨.polynomial 55, [1, 79, 88, 38, 10], ⟨357, true, (9123/50000)⟩⟩]
def state35 : List Endpoint := [⟨357, true, (9123/50000)⟩, ⟨45, true, (131181/500000)⟩, ⟨356, true, (178201/1000000)⟩, ⟨136, true, (123349/1000000)⟩, ⟨346, true, (126261/1000000)⟩, ⟨236, true, (127889/1000000)⟩, ⟨239, true, (292833/1000000)⟩, ⟨36, true, (180143/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨357, true, (9123/50000)⟩, ⟨45, true, (131181/500000)⟩, ⟨356, true, (178201/1000000)⟩, ⟨136, true, (123349/1000000)⟩, ⟨346, true, (126261/1000000)⟩, ⟨236, true, (127889/1000000)⟩, ⟨239, true, (292833/1000000)⟩, ⟨36, true, (180143/1000000)⟩, ⟨39, true, (57767/125000)⟩, ⟨123, true, (279033/1000000)⟩, ⟨137, true, (5691/15625)⟩, ⟨134, true, (448821/1000000)⟩, ⟨125, true, (92687/200000)⟩, ⟨245, true, (397/1250)⟩, ⟨15, true, (59017/125000)⟩, ⟨48, true, (16257/50000)⟩, ⟨35, true, (112291/200000)⟩, ⟨146, false, (388761/1000000)⟩, ⟨456, true, (329/2500)⟩, ⟨127, true, (259559/1000000)⟩, ⟨17, true, (35767/125000)⟩, ⟨137, false, (113077/200000)⟩, ⟨267, true, (117689/1000000)⟩, ⟨567, true, (25711/250000)⟩, ⟨13, true, (454851/1000000)⟩, ⟨379, true, (38613/125000)⟩, ⟨124, true, (255339/500000)⟩, ⟨59, true, (55421/125000)⟩, ⟨24, true, (165107/500000)⟩, ⟨56, true, (2627/12500)⟩, ⟨26, true, (72107/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 18, 19, 20, 23, 27, 28, 29, 33, 35, 39, 41, 43, 47, 49, 53, 58, 59, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 74, [24, 43, 60, 52, 37], ⟨139, true, (80943/500000)⟩⟩, ⟨.polynomial 75, [12, 42, 0, 46, 22], ⟨149, true, (20091/200000)⟩⟩, ⟨.polynomial 17, [10, 45, 62, 53, 38], ⟨139, true, (5091/31250)⟩⟩, ⟨.polynomial 88, [6, 64, 53, 17, 13, 32, 42], ⟨167, true, (75257/500000)⟩⟩, ⟨.polynomial 76, [54, 31, 29, 33, 53, 65, 43], ⟨679, true, (65489/500000)⟩⟩, ⟨.polynomial 78, [57, 35, 19, 10, 29, 61, 44], ⟨126, true, (115669/500000)⟩⟩, ⟨.polynomial 79, [34, 9, 63, 30, 68, 15, 37], ⟨26, true, (30231/200000)⟩⟩, ⟨.polynomial 57, [8, 10, 25, 31, 69, 59, 38], ⟨56, true, (217423/1000000)⟩⟩]
def state36 : List Endpoint := [⟨56, true, (217423/1000000)⟩, ⟨26, true, (30231/200000)⟩, ⟨126, true, (115669/500000)⟩, ⟨679, true, (65489/500000)⟩, ⟨167, true, (75257/500000)⟩, ⟨139, true, (5091/31250)⟩, ⟨149, true, (20091/200000)⟩, ⟨139, true, (80943/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 58, [0, 33, 31, 16, 69, 57, 41], ⟨67, true, (819/5000)⟩⟩, ⟨.polynomial 59, [21, 71, 23, 66, 72, 27, 26], ⟨25, true, (25529/100000)⟩⟩, ⟨.polynomial 60, [62, 72, 24, 14, 34, 28, 49], ⟨146, true, (209941/1000000)⟩⟩, ⟨.polynomial 61, [62, 73, 38, 15, 19, 29, 50], ⟨469, true, (206891/1000000)⟩⟩, ⟨.polynomial 26, [40, 56, 38, 73, 75, 59, 50], ⟨257, true, (115343/1000000)⟩⟩, ⟨.polynomial 63, [29, 54, 27, 38, 37, 55, 47], ⟨79, true, (27423/100000)⟩⟩, ⟨.polynomial 81, [7, 76, 71], ⟨24, true, (67431/200000)⟩⟩, ⟨.polynomial 64, [22, 77, 19], ⟨34, true, (99851/250000)⟩⟩]
def state37 : List Endpoint := [⟨34, true, (99851/250000)⟩, ⟨24, true, (67431/200000)⟩, ⟨79, true, (27423/100000)⟩, ⟨257, true, (115343/1000000)⟩, ⟨469, true, (206891/1000000)⟩, ⟨146, true, (209941/1000000)⟩, ⟨25, true, (25529/100000)⟩, ⟨67, true, (819/5000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 89, [23, 8, 18], ⟨35, true, (575767/1000000)⟩⟩, ⟨.polynomial 82, [24, 8, 67], ⟨37, true, (436943/1000000)⟩⟩, ⟨.polynomial 65, [79, 4, 60], ⟨59, true, (46023/100000)⟩⟩, ⟨.polynomial 95, [24, 41, 69], ⟨237, true, (169289/500000)⟩⟩, ⟨.polynomial 83, [77, 14, 9], ⟨124, true, (534279/1000000)⟩⟩, ⟨.polynomial 31, [8, 40, 65], ⟨125, true, (233951/500000)⟩⟩, ⟨.polynomial 90, [26, 25, 11], ⟨134, true, (459551/1000000)⟩⟩, ⟨.polynomial 84, [27, 72, 11], ⟨349, true, (53269/125000)⟩⟩]
def state38 : List Endpoint := [⟨349, true, (53269/125000)⟩, ⟨134, true, (459551/1000000)⟩, ⟨125, true, (233951/500000)⟩, ⟨124, true, (534279/1000000)⟩, ⟨237, true, (169289/500000)⟩, ⟨59, true, (46023/100000)⟩, ⟨37, true, (436943/1000000)⟩, ⟨35, true, (575767/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 85, [26, 57, 73], ⟨569, false, (120447/250000)⟩⟩, ⟨.polynomial 34, [28, 75, 21], ⟨137, true, (366863/1000000)⟩⟩, ⟨.polynomial 66, [76, 75, 21], ⟨379, true, (158489/500000)⟩⟩, ⟨.polynomial 67, [50, 69, 22], ⟨569, true, (163411/500000)⟩⟩, ⟨.polynomial 38, [42], ⟨13, true, (59017/125000)⟩⟩, ⟨.polynomial 39, [6], ⟨145, false, (540449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [70, 34, 92, 37, 91, 30, 77], ⟨567, true, (25767/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [71, 35, 93, 38, 51, 5, 76], ⟨167, true, (38333/250000)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (38333/250000)⟩, ⟨567, true, (25767/250000)⟩, ⟨145, false, (540449/1000000)⟩, ⟨13, true, (59017/125000)⟩, ⟨569, true, (163411/500000)⟩, ⟨379, true, (158489/500000)⟩, ⟨137, true, (366863/1000000)⟩, ⟨569, false, (120447/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 34, 24, 39, 47, 85, 78], ⟨468, true, (35049/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 77, 53, 94, 18, 46, 12], ⟨247, true, (43861/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 78, 54, 95, 27, 90, 28], ⟨267, true, (7543/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 79, 55, 96, 19, 89, 12], ⟨347, true, (41947/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [73, 80, 56, 97, 7, 70], ⟨137, false, (562949/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [74, 81, 57, 98, 45, 70, 34], ⟨379, false, (452703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [71, 10, 87, 40, 90, 35], ⟨136, true, (124269/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [72, 81, 12, 39, 10, 53, 99], ⟨17, true, (299427/1000000)⟩⟩]
def state40 : List Endpoint := [⟨17, true, (299427/1000000)⟩, ⟨136, true, (124269/1000000)⟩, ⟨379, false, (452703/1000000)⟩, ⟨137, false, (562949/1000000)⟩, ⟨347, true, (41947/200000)⟩, ⟨267, true, (7543/62500)⟩, ⟨247, true, (43861/125000)⟩, ⟨468, true, (35049/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨17, true, (299427/1000000)⟩, ⟨136, true, (124269/1000000)⟩, ⟨379, false, (452703/1000000)⟩, ⟨137, false, (562949/1000000)⟩, ⟨347, true, (41947/200000)⟩, ⟨267, true, (7543/62500)⟩, ⟨247, true, (43861/125000)⟩, ⟨468, true, (35049/250000)⟩, ⟨167, true, (38333/250000)⟩, ⟨567, true, (25767/250000)⟩, ⟨145, false, (540449/1000000)⟩, ⟨13, true, (59017/125000)⟩, ⟨379, true, (158489/500000)⟩, ⟨569, false, (120447/250000)⟩, ⟨349, true, (53269/125000)⟩, ⟨125, true, (233951/500000)⟩, ⟨124, true, (534279/1000000)⟩, ⟨237, true, (169289/500000)⟩, ⟨59, true, (46023/100000)⟩, ⟨37, true, (436943/1000000)⟩, ⟨35, true, (575767/1000000)⟩, ⟨34, true, (99851/250000)⟩, ⟨24, true, (67431/200000)⟩, ⟨257, true, (115343/1000000)⟩, ⟨469, true, (206891/1000000)⟩, ⟨146, true, (209941/1000000)⟩, ⟨25, true, (25529/100000)⟩, ⟨56, true, (217423/1000000)⟩, ⟨26, true, (30231/200000)⟩, ⟨679, true, (65489/500000)⟩, ⟨139, true, (5091/31250)⟩, ⟨149, true, (20091/200000)⟩, ⟨357, true, (9123/50000)⟩, ⟨239, true, (292833/1000000)⟩, ⟨39, true, (57767/125000)⟩, ⟨123, true, (279033/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 35, 37, 38, 40, 46, 48, 49, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [38, 47, 12, 32, 35, 15, 60], ⟨127, true, (54759/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [4, 9, 56, 2, 60, 54, 53], ⟨456, true, (33009/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [4, 31, 56, 57, 21, 36], ⟨36, true, (1847/10000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [5, 32, 57, 58, 20, 36], ⟨236, true, (8107/62500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [6, 33, 58, 59, 8, 18], ⟨346, true, (130631/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [7, 34, 59, 60, 37, 61], ⟨356, true, (180053/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [8, 35, 60, 61, 42, 56, 37], ⟨146, false, (15401/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 56, 57, 59, 28, 27, 18], ⟨37, true, (110567/250000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (110567/250000)⟩, ⟨146, false, (15401/40000)⟩, ⟨356, true, (180053/1000000)⟩, ⟨346, true, (130631/1000000)⟩, ⟨236, true, (8107/62500)⟩, ⟨36, true, (1847/10000)⟩, ⟨456, true, (33009/250000)⟩, ⟨127, true, (54759/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [21, 37, 55, 17, 2, 64], ⟨357, true, (183221/1000000)⟩⟩, ⟨.polynomial 86, [6, 36, 3], ⟨35, true, (18193/31250)⟩⟩, ⟨.polynomial 43, [77, 74, 17], ⟨48, true, (81549/250000)⟩⟩, ⟨.polynomial 0, [77, 11, 60], ⟨15, true, (485427/1000000)⟩⟩, ⟨.polynomial 45, [8, 73, 6], ⟨235, true, (80553/200000)⟩⟩, ⟨.polynomial 91, [9, 18, 68], ⟨237, true, (1717/5000)⟩⟩, ⟨.polynomial 69, [76, 75, 12], ⟨245, true, (79509/250000)⟩⟩, ⟨.polynomial 46, [38, 14, 64], ⟨125, true, (241069/500000)⟩⟩]
def state42 : List Endpoint := [⟨125, true, (241069/500000)⟩, ⟨245, true, (79509/250000)⟩, ⟨237, true, (1717/5000)⟩, ⟨235, true, (80553/200000)⟩, ⟨15, true, (485427/1000000)⟩, ⟨48, true, (81549/250000)⟩, ⟨35, true, (18193/31250)⟩, ⟨357, true, (183221/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 92, [11, 17, 41], ⟨134, true, (464841/1000000)⟩⟩, ⟨.polynomial 70, [12, 71, 41], ⟨349, true, (215261/500000)⟩⟩, ⟨.polynomial 47, [56, 12, 72], ⟨569, false, (7499/15625)⟩⟩, ⟨.polynomial 48, [20, 74, 27], ⟨137, true, (370601/1000000)⟩⟩, ⟨.polynomial 3, [89, 77, 31, 7, 64], ⟨123, true, (290591/1000000)⟩⟩, ⟨.polynomial 49, [11, 51, 32, 77, 60], ⟨39, true, (12051/25000)⟩⟩, ⟨.polynomial 87, [14, 76, 0, 77, 24], ⟨36, true, (189883/1000000)⟩⟩, ⟨.polynomial 93, [10, 53, 2, 79, 62], ⟨239, true, (76237/250000)⟩⟩]
def state43 : List Endpoint := [⟨239, true, (76237/250000)⟩, ⟨36, true, (189883/1000000)⟩, ⟨39, true, (12051/25000)⟩, ⟨123, true, (290591/1000000)⟩, ⟨137, true, (370601/1000000)⟩, ⟨569, false, (7499/15625)⟩, ⟨349, true, (215261/500000)⟩, ⟨134, true, (464841/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 94, [10, 78, 0, 79, 26], ⟨236, true, (133191/1000000)⟩⟩, ⟨.polynomial 8, [29, 79, 7, 80, 27], ⟨346, true, (131529/1000000)⟩⟩, ⟨.polynomial 10, [83, 80, 20, 56, 64], ⟨136, true, (124669/1000000)⟩⟩, ⟨.polynomial 11, [18, 81, 83, 82, 29], ⟨356, true, (180209/1000000)⟩⟩, ⟨.polynomial 73, [54, 81, 16, 13, 68], ⟨45, true, (271563/1000000)⟩⟩, ⟨.polynomial 96, [20, 77, 85, 78, 68], ⟨579, true, (93077/1000000)⟩⟩, ⟨.polynomial 55, [2, 0, 86, 39, 11], ⟨357, true, (45997/250000)⟩⟩, ⟨.polynomial 97, [42, 77, 96, 11, 68], ⟨139, true, (3307/20000)⟩⟩]
def state44 : List Endpoint := [⟨139, true, (3307/20000)⟩, ⟨357, true, (45997/250000)⟩, ⟨579, true, (93077/1000000)⟩, ⟨45, true, (271563/1000000)⟩, ⟨356, true, (180209/1000000)⟩, ⟨136, true, (124669/1000000)⟩, ⟨346, true, (131529/1000000)⟩, ⟨236, true, (133191/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨139, true, (3307/20000)⟩, ⟨357, true, (45997/250000)⟩, ⟨579, true, (93077/1000000)⟩, ⟨45, true, (271563/1000000)⟩, ⟨356, true, (180209/1000000)⟩, ⟨136, true, (124669/1000000)⟩, ⟨346, true, (131529/1000000)⟩, ⟨236, true, (133191/1000000)⟩, ⟨239, true, (76237/250000)⟩, ⟨36, true, (189883/1000000)⟩, ⟨39, true, (12051/25000)⟩, ⟨123, true, (290591/1000000)⟩, ⟨137, true, (370601/1000000)⟩, ⟨134, true, (464841/1000000)⟩, ⟨125, true, (241069/500000)⟩, ⟨245, true, (79509/250000)⟩, ⟨15, true, (485427/1000000)⟩, ⟨48, true, (81549/250000)⟩, ⟨35, true, (18193/31250)⟩, ⟨146, false, (15401/40000)⟩, ⟨456, true, (33009/250000)⟩, ⟨127, true, (54759/200000)⟩, ⟨17, true, (299427/1000000)⟩, ⟨137, false, (562949/1000000)⟩, ⟨267, true, (7543/62500)⟩, ⟨247, true, (43861/125000)⟩, ⟨567, true, (25767/250000)⟩, ⟨13, true, (59017/125000)⟩, ⟨379, true, (158489/500000)⟩, ⟨124, true, (534279/1000000)⟩, ⟨59, true, (46023/100000)⟩, ⟨24, true, (67431/200000)⟩, ⟨56, true, (217423/1000000)⟩, ⟨26, true, (30231/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 21, 22, 25, 30, 31, 32, 35, 37, 38, 41, 43, 44, 48, 50, 54, 59, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 75, [13, 44, 0, 47, 23], ⟨149, true, (26027/250000)⟩⟩, ⟨.polynomial 17, [11, 46, 63, 54, 40], ⟨139, true, (165717/1000000)⟩⟩, ⟨.polynomial 88, [7, 65, 54, 18, 14, 34, 44], ⟨167, true, (31333/200000)⟩⟩, ⟨.polynomial 76, [55, 33, 31, 35, 54, 66, 45], ⟨679, true, (137329/1000000)⟩⟩, ⟨.polynomial 78, [58, 37, 20, 11, 31, 62, 46], ⟨126, true, (243543/1000000)⟩⟩, ⟨.polynomial 79, [36, 10, 64, 32, 69, 16, 39], ⟨26, true, (3917/25000)⟩⟩, ⟨.polynomial 57, [9, 11, 26, 33, 70, 60, 40], ⟨56, true, (44587/200000)⟩⟩, ⟨.polynomial 58, [0, 35, 33, 17, 70, 58, 43], ⟨67, true, (171313/1000000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (171313/1000000)⟩, ⟨56, true, (44587/200000)⟩, ⟨26, true, (3917/25000)⟩, ⟨126, true, (243543/1000000)⟩, ⟨679, true, (137329/1000000)⟩, ⟨167, true, (31333/200000)⟩, ⟨139, true, (165717/1000000)⟩, ⟨149, true, (26027/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 59, [22, 72, 24, 67, 73, 28, 27], ⟨25, true, (166/625)⟩⟩, ⟨.polynomial 60, [63, 73, 25, 15, 36, 29, 51], ⟨146, true, (54401/250000)⟩⟩, ⟨.polynomial 61, [63, 74, 40, 16, 20, 30, 52], ⟨469, true, (107657/500000)⟩⟩, ⟨.polynomial 98, [2, 58, 27, 36, 76, 60, 49], ⟨47, true, (15323/62500)⟩⟩, ⟨.polynomial 26, [43, 58, 41, 75, 77, 61, 53], ⟨257, true, (23823/200000)⟩⟩, ⟨.polynomial 63, [31, 57, 29, 41, 40, 15, 50], ⟨79, true, (14373/50000)⟩⟩, ⟨.polynomial 81, [8, 78, 73], ⟨24, true, (8567/25000)⟩⟩, ⟨.polynomial 64, [24, 79, 21], ⟨34, true, (103603/250000)⟩⟩]
def state46 : List Endpoint := [⟨34, true, (103603/250000)⟩, ⟨24, true, (8567/25000)⟩, ⟨79, true, (14373/50000)⟩, ⟨257, true, (23823/200000)⟩, ⟨47, true, (15323/62500)⟩, ⟨469, true, (107657/500000)⟩, ⟨146, true, (54401/250000)⟩, ⟨25, true, (166/625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 89, [25, 9, 20], ⟨35, true, (593027/1000000)⟩⟩, ⟨.polynomial 82, [26, 9, 69], ⟨37, true, (113549/250000)⟩⟩, ⟨.polynomial 95, [25, 42, 70], ⟨237, true, (346879/1000000)⟩⟩, ⟨.polynomial 83, [78, 14, 9], ⟨124, true, (554147/1000000)⟩⟩, ⟨.polynomial 31, [7, 41, 66], ⟨125, true, (48591/100000)⟩⟩, ⟨.polynomial 90, [27, 26, 11], ⟨134, true, (236901/500000)⟩⟩, ⟨.polynomial 84, [28, 73, 11], ⟨349, true, (439843/1000000)⟩⟩, ⟨.polynomial 85, [27, 59, 74], ⟨569, false, (23989/50000)⟩⟩]
def state47 : List Endpoint := [⟨569, false, (23989/50000)⟩, ⟨349, true, (439843/1000000)⟩, ⟨134, true, (236901/500000)⟩, ⟨125, true, (48591/100000)⟩, ⟨124, true, (554147/1000000)⟩, ⟨237, true, (346879/1000000)⟩, ⟨37, true, (113549/250000)⟩, ⟨35, true, (593027/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 34, [29, 76, 21], ⟨137, true, (187167/500000)⟩⟩, ⟨.polynomial 66, [77, 76, 21], ⟨379, true, (323329/1000000)⟩⟩, ⟨.polynomial 67, [52, 28, 22], ⟨569, true, (166737/500000)⟩⟩, ⟨.polynomial 38, [43], ⟨13, true, (485427/1000000)⟩⟩, ⟨.polynomial 39, [6], ⟨145, false, (263099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [72, 35, 93, 38, 92, 30, 78], ⟨567, true, (2581/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [73, 36, 94, 39, 52, 5, 77], ⟨167, true, (1969/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 35, 24, 40, 48, 86, 79], ⟨468, true, (28189/200000)⟩⟩]
def state48 : List Endpoint := [⟨468, true, (28189/200000)⟩, ⟨167, true, (1969/12500)⟩, ⟨567, true, (2581/25000)⟩, ⟨145, false, (263099/500000)⟩, ⟨13, true, (485427/1000000)⟩, ⟨569, true, (166737/500000)⟩, ⟨379, true, (323329/1000000)⟩, ⟨137, true, (187167/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 78, 54, 95, 17, 47, 12], ⟨247, true, (354779/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 79, 55, 96, 27, 91, 28], ⟨267, true, (61593/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [74, 80, 56, 97, 18, 90, 12], ⟨347, true, (106929/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [75, 81, 57, 98, 7, 72], ⟨137, false, (140269/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [76, 82, 58, 99, 46, 72, 34], ⟨379, false, (449503/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 83, 59, 100, 101, 57, 27], ⟨467, true, (32067/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [75, 84, 13, 39, 91, 83], ⟨579, true, (46579/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [75, 12, 90, 43, 93, 37], ⟨136, true, (62687/500000)⟩⟩]
def state49 : List Endpoint := [⟨136, true, (62687/500000)⟩, ⟨579, true, (46579/500000)⟩, ⟨467, true, (32067/250000)⟩, ⟨379, false, (449503/1000000)⟩, ⟨137, false, (140269/250000)⟩, ⟨347, true, (106929/500000)⟩, ⟨267, true, (61593/500000)⟩, ⟨247, true, (354779/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨136, true, (62687/500000)⟩, ⟨579, true, (46579/500000)⟩, ⟨467, true, (32067/250000)⟩, ⟨379, false, (449503/1000000)⟩, ⟨137, false, (140269/250000)⟩, ⟨347, true, (106929/500000)⟩, ⟨267, true, (61593/500000)⟩, ⟨247, true, (354779/1000000)⟩, ⟨468, true, (28189/200000)⟩, ⟨167, true, (1969/12500)⟩, ⟨567, true, (2581/25000)⟩, ⟨145, false, (263099/500000)⟩, ⟨13, true, (485427/1000000)⟩, ⟨379, true, (323329/1000000)⟩, ⟨569, false, (23989/50000)⟩, ⟨349, true, (439843/1000000)⟩, ⟨125, true, (48591/100000)⟩, ⟨124, true, (554147/1000000)⟩, ⟨237, true, (346879/1000000)⟩, ⟨37, true, (113549/250000)⟩, ⟨35, true, (593027/1000000)⟩, ⟨34, true, (103603/250000)⟩, ⟨24, true, (8567/25000)⟩, ⟨79, true, (14373/50000)⟩, ⟨257, true, (23823/200000)⟩, ⟨47, true, (15323/62500)⟩, ⟨469, true, (107657/500000)⟩, ⟨146, true, (54401/250000)⟩, ⟨25, true, (166/625)⟩, ⟨56, true, (44587/200000)⟩, ⟨26, true, (3917/25000)⟩, ⟨679, true, (137329/1000000)⟩, ⟨139, true, (165717/1000000)⟩, ⟨149, true, (26027/250000)⟩, ⟨357, true, (45997/250000)⟩, ⟨239, true, (76237/250000)⟩, ⟨39, true, (12051/25000)⟩, ⟨123, true, (290591/1000000)⟩, ⟨15, true, (485427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 38, 39, 41, 48, 50, 51, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 1, 13, 34, 12, 38, 66], ⟨17, true, (38757/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [42, 2, 14, 35, 38, 17, 62], ⟨127, true, (143079/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [6, 11, 58, 2, 62, 56, 55], ⟨456, true, (66197/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [6, 34, 58, 59, 22, 39], ⟨36, true, (96851/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [7, 35, 59, 60, 22, 39], ⟨236, true, (134859/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [8, 36, 60, 61, 10, 20], ⟨346, true, (135247/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [9, 37, 61, 62, 40, 63], ⟨356, true, (181651/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [10, 38, 62, 63, 46, 58, 40], ⟨146, false, (381877/1000000)⟩⟩]
def state50 : List Endpoint := [⟨146, false, (381877/1000000)⟩, ⟨356, true, (181651/1000000)⟩, ⟨346, true, (135247/1000000)⟩, ⟨236, true, (134859/1000000)⟩, ⟨36, true, (96851/500000)⟩, ⟨456, true, (66197/500000)⟩, ⟨127, true, (143079/500000)⟩, ⟨17, true, (38757/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 58, 59, 61, 29, 28, 20], ⟨37, true, (458531/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [23, 40, 10, 19, 2, 66], ⟨357, true, (184607/1000000)⟩⟩, ⟨.polynomial 86, [6, 39, 3], ⟨35, true, (37393/62500)⟩⟩, ⟨.polynomial 43, [79, 76, 19], ⟨48, true, (65389/200000)⟩⟩, ⟨.polynomial 0, [79, 11, 62], ⟨15, true, (62007/125000)⟩⟩, ⟨.polynomial 99, [80, 36, 14], ⟨59, true, (236809/500000)⟩⟩, ⟨.polynomial 45, [9, 76, 7], ⟨235, true, (40951/100000)⟩⟩, ⟨.polynomial 91, [10, 21, 71], ⟨237, true, (70209/200000)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (70209/200000)⟩, ⟨235, true, (40951/100000)⟩, ⟨59, true, (236809/500000)⟩, ⟨15, true, (62007/125000)⟩, ⟨48, true, (65389/200000)⟩, ⟨35, true, (37393/62500)⟩, ⟨357, true, (184607/1000000)⟩, ⟨37, true, (458531/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 69, [79, 78, 13], ⟨245, true, (159197/500000)⟩⟩, ⟨.polynomial 46, [41, 15, 67], ⟨125, true, (498273/1000000)⟩⟩, ⟨.polynomial 92, [12, 18, 45], ⟨134, true, (19129/40000)⟩⟩, ⟨.polynomial 70, [13, 74, 45], ⟨349, true, (443561/1000000)⟩⟩, ⟨.polynomial 47, [61, 13, 75], ⟨569, false, (239169/500000)⟩⟩, ⟨.polynomial 48, [21, 77, 30], ⟨137, true, (187947/500000)⟩⟩, ⟨.polynomial 3, [92, 80, 34, 7, 69], ⟨123, true, (150217/500000)⟩⟩, ⟨.polynomial 100, [70, 62, 35, 83, 81], ⟨34, false, (824207/1000000)⟩⟩]
def state52 : List Endpoint := [⟨34, false, (824207/1000000)⟩, ⟨123, true, (150217/500000)⟩, ⟨137, true, (187947/500000)⟩, ⟨569, false, (239169/500000)⟩, ⟨349, true, (443561/1000000)⟩, ⟨134, true, (19129/40000)⟩, ⟨125, true, (498273/1000000)⟩, ⟨245, true, (159197/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [13, 56, 36, 81, 66], ⟨39, true, (497473/1000000)⟩⟩, ⟨.polynomial 87, [16, 80, 0, 81, 28], ⟨36, true, (6181/31250)⟩⟩, ⟨.polynomial 93, [11, 58, 3, 83, 68], ⟨239, true, (157653/500000)⟩⟩, ⟨.polynomial 94, [11, 82, 0, 83, 30], ⟨236, true, (17233/125000)⟩⟩, ⟨.polynomial 8, [33, 83, 8, 84, 31], ⟨346, true, (8501/62500)⟩⟩, ⟨.polynomial 10, [87, 84, 22, 61, 70], ⟨136, true, (31423/250000)⟩⟩, ⟨.polynomial 11, [20, 85, 87, 86, 33], ⟨356, true, (181779/1000000)⟩⟩, ⟨.polynomial 73, [59, 85, 18, 14, 74], ⟨45, true, (279309/1000000)⟩⟩]
def state53 : List Endpoint := [⟨45, true, (279309/1000000)⟩, ⟨356, true, (181779/1000000)⟩, ⟨136, true, (31423/250000)⟩, ⟨346, true, (8501/62500)⟩, ⟨236, true, (17233/125000)⟩, ⟨239, true, (157653/500000)⟩, ⟨36, true, (6181/31250)⟩, ⟨39, true, (497473/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨45, true, (279309/1000000)⟩, ⟨356, true, (181779/1000000)⟩, ⟨136, true, (31423/250000)⟩, ⟨346, true, (8501/62500)⟩, ⟨236, true, (17233/125000)⟩, ⟨239, true, (157653/500000)⟩, ⟨36, true, (6181/31250)⟩, ⟨39, true, (497473/1000000)⟩, ⟨34, false, (824207/1000000)⟩, ⟨123, true, (150217/500000)⟩, ⟨137, true, (187947/500000)⟩, ⟨569, false, (239169/500000)⟩, ⟨134, true, (19129/40000)⟩, ⟨125, true, (498273/1000000)⟩, ⟨245, true, (159197/500000)⟩, ⟨59, true, (236809/500000)⟩, ⟨15, true, (62007/125000)⟩, ⟨48, true, (65389/200000)⟩, ⟨35, true, (37393/62500)⟩, ⟨357, true, (184607/1000000)⟩, ⟨146, false, (381877/1000000)⟩, ⟨456, true, (66197/500000)⟩, ⟨127, true, (143079/500000)⟩, ⟨17, true, (38757/125000)⟩, ⟨467, true, (32067/250000)⟩, ⟨137, false, (140269/250000)⟩, ⟨267, true, (61593/500000)⟩, ⟨247, true, (354779/1000000)⟩, ⟨567, true, (2581/25000)⟩, ⟨13, true, (485427/1000000)⟩, ⟨379, true, (323329/1000000)⟩, ⟨124, true, (554147/1000000)⟩, ⟨24, true, (8567/25000)⟩, ⟨47, true, (15323/62500)⟩, ⟨56, true, (44587/200000)⟩, ⟨26, true, (3917/25000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22, 24, 29, 30, 31, 34, 36, 38, 39, 42, 44, 45, 49, 54, 57, 61, 62, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 96, [19, 46, 54, 47, 39], ⟨579, true, (11653/125000)⟩⟩, ⟨.polynomial 55, [2, 0, 55, 29, 12], ⟨357, true, (185213/1000000)⟩⟩, ⟨.polynomial 97, [31, 47, 65, 12, 39], ⟨139, true, (42249/250000)⟩⟩, ⟨.polynomial 75, [15, 48, 0, 51, 28], ⟨149, true, (53639/500000)⟩⟩, ⟨.polynomial 88, [6, 68, 57, 20, 14, 38, 48], ⟨167, true, (80789/500000)⟩⟩, ⟨.polynomial 76, [58, 20, 35, 39, 57, 69, 49], ⟨679, true, (142359/1000000)⟩⟩, ⟨.polynomial 78, [61, 41, 22, 10, 35, 65, 50], ⟨126, true, (63397/250000)⟩⟩, ⟨.polynomial 79, [39, 9, 67, 36, 72, 16, 43], ⟨26, true, (32221/200000)⟩⟩]
def state54 : List Endpoint := [⟨26, true, (32221/200000)⟩, ⟨126, true, (63397/250000)⟩, ⟨679, true, (142359/1000000)⟩, ⟨167, true, (80789/500000)⟩, ⟨149, true, (53639/500000)⟩, ⟨139, true, (42249/250000)⟩, ⟨357, true, (185213/1000000)⟩, ⟨579, true, (11653/125000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 57, [8, 10, 29, 37, 73, 63, 44], ⟨56, true, (113673/500000)⟩⟩, ⟨.polynomial 80, [74, 19, 33, 38, 42, 11, 45], ⟨67, true, (11099/62500)⟩⟩, ⟨.polynomial 59, [23, 75, 26, 70, 76, 31, 30], ⟨25, true, (54879/200000)⟩⟩, ⟨.polynomial 60, [66, 76, 27, 14, 40, 32, 55], ⟨146, true, (111969/500000)⟩⟩, ⟨.polynomial 61, [66, 77, 27, 15, 19, 33, 56], ⟨469, true, (55569/250000)⟩⟩, ⟨.polynomial 98, [2, 61, 29, 40, 79, 63, 53], ⟨47, true, (50593/200000)⟩⟩, ⟨.polynomial 26, [46, 61, 45, 78, 80, 64, 57], ⟨257, true, (122251/1000000)⟩⟩, ⟨.polynomial 63, [33, 60, 31, 45, 44, 14, 54], ⟨79, true, (2981/10000)⟩⟩]
def state55 : List Endpoint := [⟨79, true, (2981/10000)⟩, ⟨257, true, (122251/1000000)⟩, ⟨47, true, (50593/200000)⟩, ⟨469, true, (55569/250000)⟩, ⟨146, true, (111969/500000)⟩, ⟨25, true, (54879/200000)⟩, ⟨67, true, (11099/62500)⟩, ⟨56, true, (113673/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 81, [8, 81, 76], ⟨24, true, (69421/200000)⟩⟩, ⟨.polynomial 64, [23, 82, 20], ⟨34, true, (53351/125000)⟩⟩, ⟨.polynomial 89, [24, 9, 19], ⟨35, true, (606917/1000000)⟩⟩, ⟨.polynomial 82, [25, 9, 72], ⟨37, true, (58547/125000)⟩⟩, ⟨.polynomial 95, [24, 46, 73], ⟨237, true, (7081/20000)⟩⟩, ⟨.polynomial 83, [81, 14, 9], ⟨124, true, (285263/500000)⟩⟩, ⟨.polynomial 31, [7, 44, 69], ⟨125, true, (501409/1000000)⟩⟩, ⟨.polynomial 90, [26, 25, 11], ⟨134, true, (242823/500000)⟩⟩]
def state56 : List Endpoint := [⟨134, true, (242823/500000)⟩, ⟨125, true, (501409/1000000)⟩, ⟨124, true, (285263/500000)⟩, ⟨237, true, (7081/20000)⟩, ⟨37, true, (58547/125000)⟩, ⟨35, true, (606917/1000000)⟩, ⟨34, true, (53351/125000)⟩, ⟨24, true, (69421/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 84, [27, 76, 11], ⟨349, true, (112823/250000)⟩⟩, ⟨.polynomial 85, [26, 63, 77], ⟨569, false, (47821/100000)⟩⟩, ⟨.polynomial 34, [28, 79, 21], ⟨137, true, (38027/100000)⟩⟩, ⟨.polynomial 66, [80, 79, 21], ⟨379, true, (328359/1000000)⟩⟩, ⟨.polynomial 67, [56, 27, 22], ⟨569, true, (338823/1000000)⟩⟩, ⟨.polynomial 38, [45], ⟨13, true, (62007/125000)⟩⟩, ⟨.polynomial 39, [6], ⟨145, false, (257177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [39, 34, 96, 37, 95, 29, 81], ⟨567, true, (25851/250000)⟩⟩]
def state57 : List Endpoint := [⟨567, true, (25851/250000)⟩, ⟨145, false, (257177/500000)⟩, ⟨13, true, (62007/125000)⟩, ⟨569, true, (338823/1000000)⟩, ⟨379, true, (328359/1000000)⟩, ⟨137, true, (38027/100000)⟩, ⟨569, false, (47821/100000)⟩, ⟨349, true, (112823/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 33, 23, 38, 49, 88, 81], ⟨468, true, (70759/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 80, 56, 97, 16, 47, 11], ⟨247, true, (357967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 81, 57, 98, 26, 93, 27], ⟨267, true, (5009/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [77, 82, 58, 99, 17, 92, 11], ⟨347, true, (108637/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [78, 83, 59, 100, 6, 75], ⟨137, false, (559579/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [79, 84, 60, 101, 44, 75, 34], ⟨379, false, (223433/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [80, 85, 61, 102, 103, 59, 26], ⟨467, true, (129957/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [78, 86, 12, 37, 93, 85], ⟨579, true, (11661/125000)⟩⟩]
def state58 : List Endpoint := [⟨579, true, (11661/125000)⟩, ⟨467, true, (129957/1000000)⟩, ⟨379, false, (223433/500000)⟩, ⟨137, false, (559579/1000000)⟩, ⟨347, true, (108637/500000)⟩, ⟨267, true, (5009/40000)⟩, ⟨247, true, (357967/1000000)⟩, ⟨468, true, (70759/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨579, true, (11661/125000)⟩, ⟨467, true, (129957/1000000)⟩, ⟨379, false, (223433/500000)⟩, ⟨137, false, (559579/1000000)⟩, ⟨347, true, (108637/500000)⟩, ⟨267, true, (5009/40000)⟩, ⟨247, true, (357967/1000000)⟩, ⟨468, true, (70759/500000)⟩, ⟨567, true, (25851/250000)⟩, ⟨145, false, (257177/500000)⟩, ⟨13, true, (62007/125000)⟩, ⟨569, true, (338823/1000000)⟩, ⟨379, true, (328359/1000000)⟩, ⟨569, false, (47821/100000)⟩, ⟨349, true, (112823/250000)⟩, ⟨125, true, (501409/1000000)⟩, ⟨124, true, (285263/500000)⟩, ⟨237, true, (7081/20000)⟩, ⟨37, true, (58547/125000)⟩, ⟨35, true, (606917/1000000)⟩, ⟨34, true, (53351/125000)⟩, ⟨24, true, (69421/200000)⟩, ⟨79, true, (2981/10000)⟩, ⟨257, true, (122251/1000000)⟩, ⟨47, true, (50593/200000)⟩, ⟨469, true, (55569/250000)⟩, ⟨146, true, (111969/500000)⟩, ⟨25, true, (54879/200000)⟩, ⟨56, true, (113673/500000)⟩, ⟨26, true, (32221/200000)⟩, ⟨679, true, (142359/1000000)⟩, ⟨167, true, (80789/500000)⟩, ⟨149, true, (53639/500000)⟩, ⟨139, true, (42249/250000)⟩, ⟨357, true, (185213/1000000)⟩, ⟨356, true, (181779/1000000)⟩, ⟨239, true, (157653/500000)⟩, ⟨39, true, (497473/1000000)⟩, ⟨123, true, (150217/500000)⟩, ⟨15, true, (62007/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 41, 45, 47, 49, 56, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [42, 11, 56, 35, 59, 33], ⟨136, true, (126511/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 1, 13, 35, 11, 40, 68], ⟨17, true, (318697/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [44, 2, 14, 36, 40, 17, 64], ⟨127, true, (59359/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [6, 34, 60, 2, 64, 58, 57], ⟨456, true, (132721/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [6, 34, 60, 61, 22, 41], ⟨36, true, (12563/62500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [7, 35, 61, 62, 22, 41], ⟨236, true, (139303/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [8, 36, 62, 63, 10, 20], ⟨346, true, (139139/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [9, 37, 63, 64, 41, 65], ⟨356, true, (91489/500000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (91489/500000)⟩, ⟨346, true, (139139/1000000)⟩, ⟨236, true, (139303/1000000)⟩, ⟨36, true, (12563/62500)⟩, ⟨456, true, (132721/1000000)⟩, ⟨127, true, (59359/200000)⟩, ⟨17, true, (318697/1000000)⟩, ⟨136, true, (126511/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [10, 38, 64, 65, 48, 60, 40], ⟨146, false, (23701/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 60, 61, 63, 29, 28, 19], ⟨37, true, (235947/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [23, 40, 10, 18, 2, 68], ⟨357, true, (185759/1000000)⟩⟩, ⟨.polynomial 86, [6, 39, 3], ⟨35, true, (152833/250000)⟩⟩, ⟨.polynomial 43, [81, 78, 19], ⟨48, true, (163759/500000)⟩⟩, ⟨.polynomial 0, [81, 11, 64], ⟨15, true, (504697/1000000)⟩⟩, ⟨.polynomial 99, [82, 36, 14], ⟨59, true, (121097/250000)⟩⟩, ⟨.polynomial 45, [9, 78, 7], ⟨235, true, (415281/1000000)⟩⟩]
def state60 : List Endpoint := [⟨235, true, (415281/1000000)⟩, ⟨59, true, (121097/250000)⟩, ⟨15, true, (504697/1000000)⟩, ⟨48, true, (163759/500000)⟩, ⟨35, true, (152833/250000)⟩, ⟨357, true, (185759/1000000)⟩, ⟨37, true, (235947/500000)⟩, ⟨146, false, (23701/62500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 91, [10, 21, 73], ⟨237, true, (44691/125000)⟩⟩, ⟨.polynomial 69, [81, 80, 13], ⟨245, true, (318721/1000000)⟩⟩, ⟨.polynomial 46, [41, 15, 69], ⟨125, true, (256023/500000)⟩⟩, ⟨.polynomial 92, [12, 18, 45], ⟨134, true, (122397/250000)⟩⟩, ⟨.polynomial 70, [13, 76, 45], ⟨349, true, (90883/200000)⟩⟩, ⟨.polynomial 47, [63, 13, 77], ⟨569, false, (477011/1000000)⟩⟩, ⟨.polynomial 48, [21, 79, 53], ⟨137, true, (381089/1000000)⟩⟩, ⟨.polynomial 3, [94, 82, 33, 7, 71], ⟨123, true, (154333/500000)⟩⟩]
def state61 : List Endpoint := [⟨123, true, (154333/500000)⟩, ⟨137, true, (381089/1000000)⟩, ⟨569, false, (477011/1000000)⟩, ⟨349, true, (90883/200000)⟩, ⟨134, true, (122397/250000)⟩, ⟨125, true, (256023/500000)⟩, ⟨245, true, (318721/1000000)⟩, ⟨237, true, (44691/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 100, [72, 64, 34, 85, 83], ⟨34, false, (164463/200000)⟩⟩, ⟨.polynomial 49, [13, 58, 35, 83, 68], ⟨39, true, (255321/500000)⟩⟩, ⟨.polynomial 87, [16, 82, 0, 83, 28], ⟨36, true, (204481/1000000)⟩⟩, ⟨.polynomial 93, [11, 60, 3, 85, 70], ⟨239, true, (81117/250000)⟩⟩, ⟨.polynomial 94, [11, 84, 0, 85, 30], ⟨236, true, (70967/500000)⟩⟩, ⟨.polynomial 8, [33, 85, 8, 86, 31], ⟨346, true, (139789/1000000)⟩⟩, ⟨.polynomial 10, [89, 86, 22, 63, 72], ⟨136, true, (6339/50000)⟩⟩, ⟨.polynomial 11, [20, 87, 89, 88, 33], ⟨356, true, (183091/1000000)⟩⟩]
def state62 : List Endpoint := [⟨356, true, (183091/1000000)⟩, ⟨136, true, (6339/50000)⟩, ⟨346, true, (139789/1000000)⟩, ⟨236, true, (70967/500000)⟩, ⟨239, true, (81117/250000)⟩, ⟨36, true, (204481/1000000)⟩, ⟨39, true, (255321/500000)⟩, ⟨34, false, (164463/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨356, true, (183091/1000000)⟩, ⟨136, true, (6339/50000)⟩, ⟨346, true, (139789/1000000)⟩, ⟨236, true, (70967/500000)⟩, ⟨239, true, (81117/250000)⟩, ⟨36, true, (204481/1000000)⟩, ⟨39, true, (255321/500000)⟩, ⟨34, false, (164463/200000)⟩, ⟨123, true, (154333/500000)⟩, ⟨137, true, (381089/1000000)⟩, ⟨569, false, (477011/1000000)⟩, ⟨134, true, (122397/250000)⟩, ⟨125, true, (256023/500000)⟩, ⟨245, true, (318721/1000000)⟩, ⟨59, true, (121097/250000)⟩, ⟨15, true, (504697/1000000)⟩, ⟨48, true, (163759/500000)⟩, ⟨35, true, (152833/250000)⟩, ⟨357, true, (185759/1000000)⟩, ⟨146, false, (23701/62500)⟩, ⟨456, true, (132721/1000000)⟩, ⟨127, true, (59359/200000)⟩, ⟨17, true, (318697/1000000)⟩, ⟨467, true, (129957/1000000)⟩, ⟨137, false, (559579/1000000)⟩, ⟨267, true, (5009/40000)⟩, ⟨247, true, (357967/1000000)⟩, ⟨567, true, (25851/250000)⟩, ⟨13, true, (62007/125000)⟩, ⟨379, true, (328359/1000000)⟩, ⟨124, true, (285263/500000)⟩, ⟨24, true, (69421/200000)⟩, ⟨47, true, (50593/200000)⟩, ⟨25, true, (54879/200000)⟩, ⟨56, true, (113673/500000)⟩, ⟨26, true, (32221/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 23, 28, 29, 30, 33, 35, 37, 38, 40, 42, 44, 48, 53, 56, 59, 60, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 73, [33, 51, 15, 13, 40], ⟨45, true, (285773/1000000)⟩⟩, ⟨.polynomial 96, [19, 47, 55, 48, 40], ⟨579, true, (46673/500000)⟩⟩, ⟨.polynomial 55, [2, 0, 56, 29, 12], ⟨357, true, (18627/100000)⟩⟩, ⟨.polynomial 97, [31, 48, 66, 12, 40], ⟨139, true, (172101/1000000)⟩⟩, ⟨.polynomial 75, [15, 49, 0, 52, 28], ⟨149, true, (10997/100000)⟩⟩, ⟨.polynomial 88, [6, 69, 58, 20, 14, 39, 49], ⟨167, true, (165849/1000000)⟩⟩, ⟨.polynomial 76, [59, 20, 35, 40, 58, 70, 50], ⟨679, true, (146433/1000000)⟩⟩, ⟨.polynomial 78, [62, 42, 22, 10, 35, 66, 51], ⟨126, true, (130961/500000)⟩⟩]
def state63 : List Endpoint := [⟨126, true, (130961/500000)⟩, ⟨679, true, (146433/1000000)⟩, ⟨167, true, (165849/1000000)⟩, ⟨149, true, (10997/100000)⟩, ⟨139, true, (172101/1000000)⟩, ⟨357, true, (18627/100000)⟩, ⟨579, true, (46673/500000)⟩, ⟨45, true, (285773/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 79, [39, 9, 68, 36, 73, 16, 44], ⟨26, true, (164833/1000000)⟩⟩, ⟨.polynomial 57, [8, 10, 29, 37, 74, 64, 45], ⟨56, true, (5777/25000)⟩⟩, ⟨.polynomial 80, [75, 19, 33, 38, 42, 11, 46], ⟨67, true, (22881/125000)⟩⟩, ⟨.polynomial 59, [23, 76, 26, 71, 77, 31, 30], ⟨25, true, (281897/1000000)⟩⟩, ⟨.polynomial 60, [67, 77, 27, 14, 40, 32, 56], ⟨146, true, (229243/1000000)⟩⟩, ⟨.polynomial 61, [67, 78, 27, 15, 19, 33, 57], ⟨469, true, (57053/250000)⟩⟩, ⟨.polynomial 98, [2, 62, 29, 40, 80, 64, 54], ⟨47, true, (32429/125000)⟩⟩, ⟨.polynomial 26, [46, 62, 45, 79, 81, 65, 58], ⟨257, true, (6241/50000)⟩⟩]
def state64 : List Endpoint := [⟨257, true, (6241/50000)⟩, ⟨47, true, (32429/125000)⟩, ⟨469, true, (57053/250000)⟩, ⟨146, true, (229243/1000000)⟩, ⟨25, true, (281897/1000000)⟩, ⟨67, true, (22881/125000)⟩, ⟨56, true, (5777/25000)⟩, ⟨26, true, (164833/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 63, [33, 61, 31, 45, 44, 14, 55], ⟨79, true, (19173/62500)⟩⟩, ⟨.polynomial 81, [8, 82, 77], ⟨24, true, (350833/1000000)⟩⟩, ⟨.polynomial 64, [23, 83, 20], ⟨34, true, (43727/100000)⟩⟩, ⟨.polynomial 82, [24, 8, 72], ⟨37, true, (480529/1000000)⟩⟩, ⟨.polynomial 95, [23, 45, 73], ⟨237, true, (360159/1000000)⟩⟩, ⟨.polynomial 83, [81, 13, 8], ⟨124, true, (116833/200000)⟩⟩, ⟨.polynomial 31, [6, 43, 69], ⟨125, true, (102923/200000)⟩⟩, ⟨.polynomial 90, [25, 24, 10], ⟨134, true, (123953/250000)⟩⟩]
def state65 : List Endpoint := [⟨134, true, (123953/250000)⟩, ⟨125, true, (102923/200000)⟩, ⟨124, true, (116833/200000)⟩, ⟨237, true, (360159/1000000)⟩, ⟨37, true, (480529/1000000)⟩, ⟨34, true, (43727/100000)⟩, ⟨24, true, (350833/1000000)⟩, ⟨79, true, (19173/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 84, [26, 76, 10], ⟨349, true, (461001/1000000)⟩⟩, ⟨.polynomial 85, [25, 63, 77], ⟨569, false, (238449/500000)⟩⟩, ⟨.polynomial 34, [27, 79, 20], ⟨137, true, (385629/1000000)⟩⟩, ⟨.polynomial 66, [80, 79, 20], ⟨379, true, (332433/1000000)⟩⟩, ⟨.polynomial 67, [55, 26, 21], ⟨569, true, (343183/1000000)⟩⟩, ⟨.polynomial 38, [44], ⟨13, true, (504697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [37, 32, 95, 35, 94, 27, 80], ⟨567, true, (25887/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 31, 21, 36, 47, 87, 80], ⟨468, true, (35497/250000)⟩⟩]
def state66 : List Endpoint := [⟨468, true, (35497/250000)⟩, ⟨567, true, (25887/250000)⟩, ⟨13, true, (504697/1000000)⟩, ⟨569, true, (343183/1000000)⟩, ⟨379, true, (332433/1000000)⟩, ⟨137, true, (385629/1000000)⟩, ⟨569, false, (238449/500000)⟩, ⟨349, true, (461001/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 79, 54, 96, 14, 45, 10], ⟨247, true, (7213/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 80, 55, 97, 24, 92, 25], ⟨267, true, (5077/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [76, 81, 56, 98, 15, 91, 10], ⟨347, true, (220181/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [77, 82, 57, 99, 5, 74], ⟨137, false, (558361/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [78, 83, 58, 100, 42, 74, 32], ⟨379, false, (444573/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [79, 84, 59, 101, 102, 57, 24], ⟨467, true, (65689/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [77, 85, 11, 35, 92, 84], ⟨579, true, (467/5000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [77, 10, 91, 39, 94, 35], ⟨136, true, (127561/1000000)⟩⟩]
def state67 : List Endpoint := [⟨136, true, (127561/1000000)⟩, ⟨579, true, (467/5000)⟩, ⟨467, true, (65689/500000)⟩, ⟨379, false, (444573/1000000)⟩, ⟨137, false, (558361/1000000)⟩, ⟨347, true, (220181/1000000)⟩, ⟨267, true, (5077/40000)⟩, ⟨247, true, (7213/20000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨136, true, (127561/1000000)⟩, ⟨579, true, (467/5000)⟩, ⟨467, true, (65689/500000)⟩, ⟨379, false, (444573/1000000)⟩, ⟨137, false, (558361/1000000)⟩, ⟨347, true, (220181/1000000)⟩, ⟨267, true, (5077/40000)⟩, ⟨247, true, (7213/20000)⟩, ⟨468, true, (35497/250000)⟩, ⟨567, true, (25887/250000)⟩, ⟨13, true, (504697/1000000)⟩, ⟨379, true, (332433/1000000)⟩, ⟨569, false, (238449/500000)⟩, ⟨349, true, (461001/1000000)⟩, ⟨125, true, (102923/200000)⟩, ⟨124, true, (116833/200000)⟩, ⟨237, true, (360159/1000000)⟩, ⟨37, true, (480529/1000000)⟩, ⟨24, true, (350833/1000000)⟩, ⟨79, true, (19173/62500)⟩, ⟨257, true, (6241/50000)⟩, ⟨47, true, (32429/125000)⟩, ⟨469, true, (57053/250000)⟩, ⟨146, true, (229243/1000000)⟩, ⟨25, true, (281897/1000000)⟩, ⟨67, true, (22881/125000)⟩, ⟨56, true, (5777/25000)⟩, ⟨26, true, (164833/1000000)⟩, ⟨679, true, (146433/1000000)⟩, ⟨167, true, (165849/1000000)⟩, ⟨149, true, (10997/100000)⟩, ⟨139, true, (172101/1000000)⟩, ⟨357, true, (18627/100000)⟩, ⟨239, true, (81117/250000)⟩, ⟨39, true, (255321/500000)⟩, ⟨123, true, (154333/500000)⟩, ⟨15, true, (504697/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 44, 46, 48, 55, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [39, 1, 11, 32, 10, 36, 64], ⟨17, true, (5091/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [40, 2, 12, 33, 36, 15, 60], ⟨127, true, (305887/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [6, 31, 56, 2, 60, 54, 53], ⟨456, true, (133041/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [6, 31, 56, 57, 20, 37], ⟨36, true, (103671/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [7, 32, 57, 58, 20, 37], ⟨236, true, (8951/62500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [8, 33, 58, 59, 10, 18], ⟨346, true, (4453/31250)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [9, 34, 59, 60, 38, 61], ⟨356, true, (184143/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [10, 35, 60, 61, 44, 56, 37], ⟨146, false, (37689/100000)⟩⟩]
def state68 : List Endpoint := [⟨146, false, (37689/100000)⟩, ⟨356, true, (184143/1000000)⟩, ⟨346, true, (4453/31250)⟩, ⟨236, true, (8951/62500)⟩, ⟨36, true, (103671/500000)⟩, ⟨456, true, (133041/1000000)⟩, ⟨127, true, (305887/1000000)⟩, ⟨17, true, (5091/15625)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [20, 36, 9, 17, 1, 63], ⟨357, true, (186751/1000000)⟩⟩, ⟨.polynomial 86, [5, 35, 2], ⟨35, true, (124513/200000)⟩⟩, ⟨.polynomial 101, [6, 35, 64], ⟨37, true, (48339/100000)⟩⟩, ⟨.polynomial 43, [77, 74, 19], ⟨48, true, (81997/250000)⟩⟩, ⟨.polynomial 0, [77, 11, 60], ⟨15, true, (31989/62500)⟩⟩, ⟨.polynomial 99, [78, 32, 14], ⟨59, true, (30823/62500)⟩⟩, ⟨.polynomial 45, [9, 74, 7], ⟨235, true, (420359/1000000)⟩⟩, ⟨.polynomial 91, [10, 21, 69], ⟨237, true, (363141/1000000)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (363141/1000000)⟩, ⟨235, true, (420359/1000000)⟩, ⟨59, true, (30823/62500)⟩, ⟨15, true, (31989/62500)⟩, ⟨48, true, (81997/250000)⟩, ⟨37, true, (48339/100000)⟩, ⟨35, true, (124513/200000)⟩, ⟨357, true, (186751/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 69, [77, 76, 13], ⟨245, true, (319041/1000000)⟩⟩, ⟨.polynomial 46, [37, 15, 65], ⟨125, true, (523707/1000000)⟩⟩, ⟨.polynomial 92, [12, 18, 41], ⟨134, true, (4993/10000)⟩⟩, ⟨.polynomial 70, [13, 72, 41], ⟨349, true, (115927/250000)⟩⟩, ⟨.polynomial 47, [59, 13, 73], ⟨569, false, (237923/500000)⟩⟩, ⟨.polynomial 48, [21, 75, 50], ⟨137, true, (38641/100000)⟩⟩, ⟨.polynomial 3, [90, 78, 32, 7, 67], ⟨123, true, (78921/250000)⟩⟩, ⟨.polynomial 100, [68, 60, 33, 81, 79], ⟨34, false, (820777/1000000)⟩⟩]
def state70 : List Endpoint := [⟨34, false, (820777/1000000)⟩, ⟨123, true, (78921/250000)⟩, ⟨137, true, (38641/100000)⟩, ⟨569, false, (237923/500000)⟩, ⟨349, true, (115927/250000)⟩, ⟨134, true, (4993/10000)⟩, ⟨125, true, (523707/1000000)⟩, ⟨245, true, (319041/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 49, [14, 55, 34, 79, 64], ⟨39, true, (8154/15625)⟩⟩, ⟨.polynomial 87, [14, 78, 0, 79, 28], ⟨36, true, (105143/500000)⟩⟩, ⟨.polynomial 93, [11, 57, 3, 81, 66], ⟨239, true, (332493/1000000)⟩⟩, ⟨.polynomial 94, [11, 80, 0, 81, 30], ⟨236, true, (145519/1000000)⟩⟩, ⟨.polynomial 8, [33, 81, 8, 82, 31], ⟨346, true, (71531/500000)⟩⟩, ⟨.polynomial 10, [85, 82, 22, 60, 68], ⟨136, true, (127801/1000000)⟩⟩, ⟨.polynomial 11, [21, 83, 85, 84, 33], ⟨356, true, (184243/1000000)⟩⟩, ⟨.polynomial 73, [55, 83, 18, 14, 72], ⟨45, true, (291223/1000000)⟩⟩]
def state71 : List Endpoint := [⟨45, true, (291223/1000000)⟩, ⟨356, true, (184243/1000000)⟩, ⟨136, true, (127801/1000000)⟩, ⟨346, true, (71531/500000)⟩, ⟨236, true, (145519/1000000)⟩, ⟨239, true, (332493/1000000)⟩, ⟨36, true, (105143/500000)⟩, ⟨39, true, (8154/15625)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨45, true, (291223/1000000)⟩, ⟨356, true, (184243/1000000)⟩, ⟨136, true, (127801/1000000)⟩, ⟨346, true, (71531/500000)⟩, ⟨236, true, (145519/1000000)⟩, ⟨239, true, (332493/1000000)⟩, ⟨36, true, (105143/500000)⟩, ⟨39, true, (8154/15625)⟩, ⟨34, false, (820777/1000000)⟩, ⟨123, true, (78921/250000)⟩, ⟨137, true, (38641/100000)⟩, ⟨569, false, (237923/500000)⟩, ⟨134, true, (4993/10000)⟩, ⟨125, true, (523707/1000000)⟩, ⟨59, true, (30823/62500)⟩, ⟨15, true, (31989/62500)⟩, ⟨48, true, (81997/250000)⟩, ⟨35, true, (124513/200000)⟩, ⟨357, true, (186751/1000000)⟩, ⟨146, false, (37689/100000)⟩, ⟨456, true, (133041/1000000)⟩, ⟨127, true, (305887/1000000)⟩, ⟨17, true, (5091/15625)⟩, ⟨467, true, (65689/500000)⟩, ⟨137, false, (558361/1000000)⟩, ⟨267, true, (5077/40000)⟩, ⟨247, true, (7213/20000)⟩, ⟨567, true, (25887/250000)⟩, ⟨13, true, (504697/1000000)⟩, ⟨379, true, (332433/1000000)⟩, ⟨124, true, (116833/200000)⟩, ⟨24, true, (350833/1000000)⟩, ⟨47, true, (32429/125000)⟩, ⟨56, true, (5777/25000)⟩, ⟨26, true, (164833/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20, 22, 23, 24, 29, 30, 31, 34, 36, 38, 39, 41, 42, 43, 47, 50, 53, 58, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 96, [18, 45, 53, 46, 38], ⟨579, true, (93451/1000000)⟩⟩, ⟨.polynomial 55, [2, 0, 54, 28, 12], ⟨357, true, (187203/1000000)⟩⟩, ⟨.polynomial 97, [30, 46, 64, 12, 38], ⟨139, true, (174841/1000000)⟩⟩, ⟨.polynomial 75, [15, 47, 0, 50, 27], ⟨149, true, (28071/250000)⟩⟩, ⟨.polynomial 88, [6, 67, 56, 19, 14, 37, 47], ⟨167, true, (8487/50000)⟩⟩, ⟨.polynomial 76, [57, 19, 34, 38, 56, 68, 48], ⟨679, true, (74919/500000)⟩⟩, ⟨.polynomial 78, [60, 40, 21, 10, 34, 64, 49], ⟨126, true, (134519/500000)⟩⟩, ⟨.polynomial 79, [38, 9, 66, 35, 71, 16, 42], ⟨26, true, (33601/200000)⟩⟩]
def state72 : List Endpoint := [⟨26, true, (33601/200000)⟩, ⟨126, true, (134519/500000)⟩, ⟨679, true, (74919/500000)⟩, ⟨167, true, (8487/50000)⟩, ⟨149, true, (28071/250000)⟩, ⟨139, true, (174841/1000000)⟩, ⟨357, true, (187203/1000000)⟩, ⟨579, true, (93451/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 57, [8, 10, 28, 36, 72, 62, 43], ⟨56, true, (117133/500000)⟩⟩, ⟨.polynomial 80, [73, 19, 32, 37, 41, 11, 44], ⟨67, true, (187791/1000000)⟩⟩, ⟨.polynomial 59, [23, 74, 25, 69, 75, 30, 29], ⟨25, true, (9011/31250)⟩⟩, ⟨.polynomial 60, [65, 75, 26, 14, 39, 31, 54], ⟨146, true, (233783/1000000)⟩⟩, ⟨.polynomial 61, [65, 76, 26, 15, 19, 32, 55], ⟨469, true, (233343/1000000)⟩⟩, ⟨.polynomial 98, [2, 60, 28, 39, 78, 62, 52], ⟨47, true, (132439/500000)⟩⟩, ⟨.polynomial 26, [45, 60, 44, 77, 79, 63, 56], ⟨257, true, (25393/200000)⟩⟩, ⟨.polynomial 63, [32, 59, 30, 44, 43, 14, 53], ⟨79, true, (313989/1000000)⟩⟩]
def state73 : List Endpoint := [⟨79, true, (313989/1000000)⟩, ⟨257, true, (25393/200000)⟩, ⟨47, true, (132439/500000)⟩, ⟨469, true, (233343/1000000)⟩, ⟨146, true, (233783/1000000)⟩, ⟨25, true, (9011/31250)⟩, ⟨67, true, (187791/1000000)⟩, ⟨56, true, (117133/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 81, [8, 80, 75], ⟨24, true, (70801/200000)⟩⟩, ⟨.polynomial 64, [23, 81, 20], ⟨34, true, (111587/250000)⟩⟩, ⟨.polynomial 82, [24, 8, 70], ⟨37, true, (491077/1000000)⟩⟩, ⟨.polynomial 95, [23, 44, 71], ⟨237, true, (91361/250000)⟩⟩, ⟨.polynomial 31, [5, 41, 66], ⟨125, true, (131463/250000)⟩⟩, ⟨.polynomial 90, [24, 23, 9], ⟨134, true, (252323/500000)⟩⟩, ⟨.polynomial 84, [25, 73, 9], ⟨349, true, (93881/200000)⟩⟩, ⟨.polynomial 85, [24, 60, 74], ⟨569, false, (237873/500000)⟩⟩]
def state74 : List Endpoint := [⟨569, false, (237873/500000)⟩, ⟨349, true, (93881/200000)⟩, ⟨134, true, (252323/500000)⟩, ⟨125, true, (131463/250000)⟩, ⟨237, true, (91361/250000)⟩, ⟨37, true, (491077/1000000)⟩, ⟨34, true, (111587/250000)⟩, ⟨24, true, (70801/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 34, [26, 76, 19], ⟨137, true, (390541/1000000)⟩⟩, ⟨.polynomial 66, [77, 76, 19], ⟨379, true, (167919/500000)⟩⟩, ⟨.polynomial 67, [53, 25, 20], ⟨569, true, (346837/1000000)⟩⟩, ⟨.polynomial 38, [42], ⟨13, true, (31989/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [36, 31, 92, 34, 91, 26, 77], ⟨567, true, (103673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 30, 20, 35, 45, 84, 77], ⟨468, true, (28479/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 76, 52, 93, 22, 88, 23], ⟨267, true, (64187/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 77, 53, 94, 13, 87, 9], ⟨347, true, (44541/200000)⟩⟩]
def state75 : List Endpoint := [⟨347, true, (44541/200000)⟩, ⟨267, true, (64187/500000)⟩, ⟨468, true, (28479/200000)⟩, ⟨567, true, (103673/1000000)⟩, ⟨13, true, (31989/62500)⟩, ⟨569, true, (346837/1000000)⟩, ⟨379, true, (167919/500000)⟩, ⟨137, true, (390541/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨347, true, (44541/200000)⟩, ⟨267, true, (64187/500000)⟩, ⟨468, true, (28479/200000)⟩, ⟨567, true, (103673/1000000)⟩, ⟨13, true, (31989/62500)⟩, ⟨569, true, (346837/1000000)⟩, ⟨379, true, (167919/500000)⟩, ⟨137, true, (390541/1000000)⟩, ⟨569, false, (237873/500000)⟩, ⟨349, true, (93881/200000)⟩, ⟨125, true, (131463/250000)⟩, ⟨237, true, (91361/250000)⟩, ⟨37, true, (491077/1000000)⟩, ⟨24, true, (70801/200000)⟩, ⟨79, true, (313989/1000000)⟩, ⟨47, true, (132439/500000)⟩, ⟨469, true, (233343/1000000)⟩, ⟨146, true, (233783/1000000)⟩, ⟨25, true, (9011/31250)⟩, ⟨67, true, (187791/1000000)⟩, ⟨56, true, (117133/500000)⟩, ⟨679, true, (74919/500000)⟩, ⟨167, true, (8487/50000)⟩, ⟨149, true, (28071/250000)⟩, ⟨139, true, (174841/1000000)⟩, ⟨357, true, (187203/1000000)⟩, ⟨356, true, (184243/1000000)⟩, ⟨239, true, (332493/1000000)⟩, ⟨39, true, (8154/15625)⟩, ⟨123, true, (78921/250000)⟩, ⟨15, true, (31989/62500)⟩, ⟨456, true, (133041/1000000)⟩, ⟨17, true, (5091/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 33, 37, 39, 41, 47, 52, 54, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [39, 43, 32, 60, 4, 36], ⟨137, false, (557357/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [40, 44, 33, 61, 29, 36, 25], ⟨379, false, (442607/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [41, 45, 34, 62, 63, 33, 19], ⟨467, true, (26521/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [39, 46, 10, 28, 53, 45], ⟨579, true, (93499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [39, 9, 52, 30, 55, 28], ⟨136, true, (25699/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 1, 11, 30, 9, 35, 64], ⟨17, true, (82951/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [41, 2, 12, 31, 35, 16, 60], ⟨127, true, (62741/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [6, 29, 56, 2, 60, 54, 53], ⟨456, true, (66663/500000)⟩⟩]
def state76 : List Endpoint := [⟨456, true, (66663/500000)⟩, ⟨127, true, (62741/200000)⟩, ⟨17, true, (82951/250000)⟩, ⟨136, true, (25699/200000)⟩, ⟨579, true, (93499/1000000)⟩, ⟨467, true, (26521/200000)⟩, ⟨379, false, (442607/1000000)⟩, ⟨137, false, (557357/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [6, 29, 56, 57, 20, 36], ⟨36, true, (53209/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [7, 30, 57, 58, 20, 36], ⟨236, true, (146649/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [8, 31, 58, 59, 10, 19], ⟨346, true, (5817/40000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [9, 32, 59, 60, 36, 61], ⟨356, true, (185157/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [10, 33, 60, 61, 45, 56, 35], ⟨146, false, (2999/8000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [21, 34, 9, 16, 1, 63], ⟨357, true, (187623/1000000)⟩⟩, ⟨.polynomial 86, [5, 34, 2], ⟨35, true, (632259/1000000)⟩⟩, ⟨.polynomial 101, [6, 34, 64], ⟨37, true, (493627/1000000)⟩⟩]
def state77 : List Endpoint := [⟨37, true, (493627/1000000)⟩, ⟨35, true, (632259/1000000)⟩, ⟨357, true, (187623/1000000)⟩, ⟨146, false, (2999/8000)⟩, ⟨356, true, (185157/1000000)⟩, ⟨346, true, (5817/40000)⟩, ⟨236, true, (146649/1000000)⟩, ⟨36, true, (53209/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 43, [77, 74, 18], ⟨48, true, (65679/200000)⟩⟩, ⟨.polynomial 0, [77, 11, 60], ⟨15, true, (129451/250000)⟩⟩, ⟨.polynomial 99, [78, 32, 14], ⟨59, true, (62561/125000)⟩⟩, ⟨.polynomial 45, [9, 74, 7], ⟨235, true, (212403/500000)⟩⟩, ⟨.polynomial 91, [10, 21, 69], ⟨237, true, (368023/1000000)⟩⟩, ⟨.polynomial 69, [77, 76, 13], ⟨245, true, (159663/500000)⟩⟩, ⟨.polynomial 92, [11, 17, 39], ⟨134, true, (507703/1000000)⟩⟩, ⟨.polynomial 70, [12, 71, 39], ⟨349, true, (58971/125000)⟩⟩]
def state78 : List Endpoint := [⟨349, true, (58971/125000)⟩, ⟨134, true, (507703/1000000)⟩, ⟨245, true, (159663/500000)⟩, ⟨237, true, (368023/1000000)⟩, ⟨235, true, (212403/500000)⟩, ⟨59, true, (62561/125000)⟩, ⟨15, true, (129451/250000)⟩, ⟨48, true, (65679/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 48, [19, 73, 46], ⟨137, true, (78247/200000)⟩⟩, ⟨.polynomial 3, [88, 76, 29, 5, 65], ⟨123, true, (321699/1000000)⟩⟩, ⟨.polynomial 49, [11, 50, 30, 76, 62], ⟨39, true, (531379/1000000)⟩⟩, ⟨.polynomial 87, [11, 75, 0, 76, 25], ⟨36, true, (53843/250000)⟩⟩, ⟨.polynomial 93, [8, 52, 2, 78, 64], ⟨239, true, (339457/1000000)⟩⟩, ⟨.polynomial 94, [8, 77, 0, 78, 27], ⟨236, true, (74327/500000)⟩⟩, ⟨.polynomial 8, [30, 78, 6, 79, 28], ⟨346, true, (145921/1000000)⟩⟩, ⟨.polynomial 10, [82, 79, 19, 55, 66], ⟨136, true, (128707/1000000)⟩⟩]
def state79 : List Endpoint := [⟨136, true, (128707/1000000)⟩, ⟨346, true, (145921/1000000)⟩, ⟨236, true, (74327/500000)⟩, ⟨239, true, (339457/1000000)⟩, ⟨36, true, (53843/250000)⟩, ⟨39, true, (531379/1000000)⟩, ⟨123, true, (321699/1000000)⟩, ⟨137, true, (78247/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨136, true, (128707/1000000)⟩, ⟨346, true, (145921/1000000)⟩, ⟨236, true, (74327/500000)⟩, ⟨36, true, (53843/250000)⟩, ⟨39, true, (531379/1000000)⟩, ⟨123, true, (321699/1000000)⟩, ⟨137, true, (78247/200000)⟩, ⟨134, true, (507703/1000000)⟩, ⟨245, true, (159663/500000)⟩, ⟨59, true, (62561/125000)⟩, ⟨15, true, (129451/250000)⟩, ⟨48, true, (65679/200000)⟩, ⟨35, true, (632259/1000000)⟩, ⟨357, true, (187623/1000000)⟩, ⟨146, false, (2999/8000)⟩, ⟨456, true, (66663/500000)⟩, ⟨127, true, (62741/200000)⟩, ⟨17, true, (82951/250000)⟩, ⟨467, true, (26521/200000)⟩, ⟨379, false, (442607/1000000)⟩, ⟨137, false, (557357/1000000)⟩, ⟨267, true, (64187/500000)⟩, ⟨567, true, (103673/1000000)⟩, ⟨13, true, (31989/62500)⟩, ⟨379, true, (167919/500000)⟩, ⟨24, true, (70801/200000)⟩, ⟨47, true, (132439/500000)⟩, ⟨25, true, (9011/31250)⟩, ⟨56, true, (117133/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 4, 5, 6, 7, 9, 10, 13, 14, 15, 17, 18, 19, 24, 25, 26, 29, 30, 31, 33, 35, 36, 38, 45, 47, 50, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 87, 88, 89, 91, 92, 93, 94, 95] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 11, [13, 43, 45, 44, 19], ⟨356, true, (37049/200000)⟩⟩, ⟨.polynomial 73, [28, 43, 11, 9, 34], ⟨45, true, (59173/200000)⟩⟩, ⟨.polynomial 96, [15, 40, 47, 41, 34], ⟨579, true, (11693/125000)⟩⟩, ⟨.polynomial 97, [26, 40, 54, 9, 33], ⟨139, true, (88593/500000)⟩⟩, ⟨.polynomial 75, [11, 41, 0, 44, 24], ⟨149, true, (114279/1000000)⟩⟩, ⟨.polynomial 88, [5, 57, 49, 15, 11, 33, 41], ⟨167, true, (34633/200000)⟩⟩, ⟨.polynomial 76, [50, 15, 30, 34, 49, 58, 42], ⟨679, true, (152733/1000000)⟩⟩, ⟨.polynomial 79, [32, 7, 56, 30, 60, 12, 36], ⟨26, true, (42677/250000)⟩⟩]
def state80 : List Endpoint := [⟨26, true, (42677/250000)⟩, ⟨679, true, (152733/1000000)⟩, ⟨167, true, (34633/200000)⟩, ⟨149, true, (114279/1000000)⟩, ⟨139, true, (88593/500000)⟩, ⟨579, true, (11693/125000)⟩, ⟨45, true, (59173/200000)⟩, ⟨356, true, (37049/200000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 57, [6, 8, 23, 31, 61, 54, 37], ⟨56, true, (118489/500000)⟩⟩, ⟨.polynomial 80, [62, 15, 27, 32, 35, 9, 38], ⟨67, true, (95941/500000)⟩⟩, ⟨.polynomial 102, [20, 53, 48, 13, 61, 9, 44], ⟨136, true, (25883/200000)⟩⟩, ⟨.polynomial 103, [65, 29, 27, 64, 28, 60, 25], ⟨27, true, (48259/250000)⟩⟩, ⟨.polynomial 63, [24, 49, 22, 36, 35, 9, 44], ⟨79, true, (20007/62500)⟩⟩, ⟨.polynomial 81, [5, 66, 62], ⟨24, true, (89177/250000)⟩⟩, ⟨.polynomial 64, [17, 67, 15], ⟨34, true, (454293/1000000)⟩⟩, ⟨.polynomial 89, [18, 6, 14], ⟨35, true, (127519/200000)⟩⟩]
def state81 : List Endpoint := [⟨35, true, (127519/200000)⟩, ⟨34, true, (454293/1000000)⟩, ⟨24, true, (89177/250000)⟩, ⟨79, true, (20007/62500)⟩, ⟨27, true, (48259/250000)⟩, ⟨136, true, (25883/200000)⟩, ⟨67, true, (95941/500000)⟩, ⟨56, true, (118489/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 82, [19, 6, 60], ⟨37, true, (250127/500000)⟩⟩, ⟨.polynomial 65, [69, 4, 14], ⟨59, true, (15833/31250)⟩⟩, ⟨.polynomial 30, [20, 66, 17], ⟨235, true, (426899/1000000)⟩⟩, ⟨.polynomial 95, [21, 40, 63], ⟨237, true, (92507/250000)⟩⟩, ⟨.polynomial 34, [9, 64, 14], ⟨137, true, (19779/50000)⟩⟩, ⟨.polynomial 66, [65, 64, 14], ⟨379, true, (338733/1000000)⟩⟩, ⟨.polynomial 67, [44, 19, 15], ⟨569, true, (6999/20000)⟩⟩, ⟨.polynomial 38, [33], ⟨13, true, (129451/250000)⟩⟩]
def state82 : List Endpoint := [⟨13, true, (129451/250000)⟩, ⟨569, true, (6999/20000)⟩, ⟨379, true, (338733/1000000)⟩, ⟨137, true, (19779/50000)⟩, ⟨237, true, (92507/250000)⟩, ⟨235, true, (426899/1000000)⟩, ⟨59, true, (15833/31250)⟩, ⟨37, true, (250127/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨13, true, (129451/250000)⟩, ⟨569, true, (6999/20000)⟩, ⟨379, true, (338733/1000000)⟩, ⟨137, true, (19779/50000)⟩, ⟨237, true, (92507/250000)⟩, ⟨235, true, (426899/1000000)⟩, ⟨59, true, (15833/31250)⟩, ⟨37, true, (250127/500000)⟩, ⟨35, true, (127519/200000)⟩, ⟨34, true, (454293/1000000)⟩, ⟨24, true, (89177/250000)⟩, ⟨79, true, (20007/62500)⟩, ⟨27, true, (48259/250000)⟩, ⟨679, true, (152733/1000000)⟩, ⟨149, true, (114279/1000000)⟩, ⟨139, true, (88593/500000)⟩, ⟨579, true, (11693/125000)⟩, ⟨45, true, (59173/200000)⟩, ⟨356, true, (37049/200000)⟩, ⟨39, true, (531379/1000000)⟩, ⟨15, true, (129451/250000)⟩, ⟨48, true, (65679/200000)⟩, ⟨17, true, (82951/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 19, 20, 21, 22, 23, 28, 34, 35, 41, 53, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 79] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [27, 31, 22, 42, 19, 24, 15], ⟨379, false, (88187/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [27, 17, 12, 43, 9, 38], ⟨357, true, (94081/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [27, 33, 5, 0, 39, 32], ⟨579, true, (93601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [27, 4, 38, 21, 3, 23, 44], ⟨16, true, (342893/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,5, true⟩, [28, 5, 39, 22, 28], ⟨356, false, (310039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [29, 6, 40, 23, 30, 35], ⟨156, false, (132433/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 3, 8, 4, 6, 26, 47], ⟨17, true, (42113/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [31, 4, 9, 5, 31], ⟨357, false, (64131/200000)⟩⟩]
def state83 : List Endpoint := [⟨357, false, (64131/200000)⟩, ⟨17, true, (42113/125000)⟩, ⟨156, false, (132433/250000)⟩, ⟨356, false, (310039/1000000)⟩, ⟨16, true, (342893/1000000)⟩, ⟨579, true, (93601/1000000)⟩, ⟨357, true, (94081/500000)⟩, ⟨379, false, (88187/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [7, 21, 43, 44, 15, 27], ⟨36, true, (217587/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [8, 22, 44, 45, 7, 46], ⟨356, true, (186061/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [9, 23, 45, 46, 33, 42, 24], ⟨146, false, (186571/500000)⟩⟩]
def state84 : List Endpoint := [⟨146, false, (186571/500000)⟩, ⟨356, true, (186061/1000000)⟩, ⟨36, true, (217587/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-454293/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-531379/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-129451/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-65679/200000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-15833/31250),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-426899/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-6999/20000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-342893/1000000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((132433/250000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93601/1000000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-42113/125000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-19779/50000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-186061/1000000),[])]
def factor22 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-217587/1000000),[])]
def factor27 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-338733/1000000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (110061081/100000000)
end CoordinateRelation34
def factor34 : Polynomial := [((-77995581/100000000),[2]), ((77995581/100000000),[1]), ((110061081/100000000),[2, 9]), ((-110061081/100000000),[1, 9])]
namespace CoordinateRelation35
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (133102369/100000000)
end CoordinateRelation35
def factor35 : Polynomial := [((220/251),[2, 11]), ((11408694619/25100000000),[0, 2]), ((-11408694619/25100000000),[0, 10]), ((-133102369/100000000),[4, 11]), ((133102369/100000000),[10]), ((-133102369/100000000),[2])]
namespace CoordinateRelation36
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (323761/250000)
end CoordinateRelation36
def factor36 : Polynomial := [((220/251),[2, 11]), ((-26264011/62750000),[5, 10]), ((26264011/62750000),[2, 5]), ((-323761/250000),[4, 11]), ((323761/250000),[10]), ((-323761/250000),[2])]
def factor37 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-89177/250000),[])]
def factor39 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-92507/250000),[])]
def factor42 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((310039/1000000),[])]
def factor43 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((186571/500000),[])]
def factor44 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation46
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation46
def factor46 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor47 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (454293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((454293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (531379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((531379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (129451/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((129451/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (65679/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((65679/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (15833/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((15833/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (426899/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((426899/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (6999/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((6999/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (342893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((342893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (132433/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((132433/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (42113/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((42113/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (19779/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((19779/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (186061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((186061/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (217587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((217587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (338733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((338733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (4393/10000) (3049/10000) (110061081/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨57, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (4393/10000) (48259/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (48259/250000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨23, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨357, false, (64131/200000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((64131/200000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (5439/10000) (133102369/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (5439/10000) (59173/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (59173/200000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (2641/5000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (279/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (89177/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((89177/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (92507/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((92507/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (310039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((310039/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, false, (186571/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((186571/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation46.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation46.rel.index facts true).getD [] = (CoordinateRelation46.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation46.rel.terms) hs (by decide +kernel) hr
    unfold factor46
    norm_num [CoordinateRelation46.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((37977/250000),(47951/250000)), ((55877/250000),(93381/250000)), ((827569/1000000),(83469/100000)), ((345627/500000),(142897/200000)), ((827569/1000000),(83469/100000)), ((790337/1000000),(830233/1000000)), ((118617/200000),(632253/1000000)), ((192159/500000),(437219/1000000)), ((280589/500000),(576969/1000000)), ((204883/250000),(42043/50000)), ((984253/1000000),1), ((37977/250000),(175139/1000000)), ((68551/500000),(14567/100000)), ((920523/1000000),(61337/62500))]

def box0 : Box := [((31/251),(285727/1000000)), ((31/251),(15823/31250)), ((137533/200000),(220/251)), ((4519/10000),(220/251)), ((350777/500000),(220/251)), ((714273/1000000),(220/251)), ((152221/500000),(713673/1000000)), ((43301/200000),(149047/250000)), ((211917/1000000),(161721/250000)), ((550851/1000000),(220/251)), ((702049/1000000),1), ((31/251),(5481/10000)), ((31/251),(508989/1000000)), ((34591/50000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(440053/1000000)⟩, ⟨1,2,true,(534533/1000000)⟩, ⟨2,0,false,(285727/1000000)⟩, ⟨2,2,true,(137533/200000)⟩, ⟨2,5,true,(714273/1000000)⟩, ⟨3,3,true,(4519/10000)⟩, ⟨3,11,false,(5481/10000)⟩, ⟨4,4,true,(350777/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(285727/1000000)), ((31/251),(112399/250000)), ((137533/200000),(220/251)), ((4519/10000),(90507/125000)), ((402499/500000),(220/251)), ((714273/1000000),(220/251)), ((152221/500000),(713673/1000000)), ((43301/200000),(149047/250000)), ((211917/1000000),(161721/250000)), ((550851/1000000),(220/251)), ((41889/50000),1), ((31/251),(476693/1000000)), ((31/251),(36499/200000)), ((41253/50000),1)]
def cutGroup1 : List Cut := [⟨4,12,false,(149223/500000)⟩, ⟨4,13,true,(41253/50000)⟩, ⟨5,1,false,(112399/250000)⟩, ⟨6,10,true,(41889/50000)⟩, ⟨7,3,false,(90507/125000)⟩, ⟨8,4,true,(402499/500000)⟩, ⟨8,12,false,(36499/200000)⟩, ⟨9,11,false,(476693/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(285727/1000000)), ((31/251),(112399/250000)), ((137533/200000),(220/251)), ((4519/10000),(72263/100000)), ((402499/500000),(220/251)), ((714273/1000000),(220/251)), ((28461/62500),(713673/1000000)), ((4357/20000),(133813/250000)), ((223711/500000),(161721/250000)), ((550851/1000000),(437847/500000)), ((41889/50000),1), ((31/251),(476693/1000000)), ((31/251),(36499/200000)), ((860639/1000000),1)]
def cutGroup2 : List Cut := [⟨10,3,false,(72263/100000)⟩, ⟨11,13,true,(860639/1000000)⟩, ⟨12,7,false,(133813/250000)⟩, ⟨13,6,true,(28461/62500)⟩, ⟨14,7,true,(4357/20000)⟩, ⟨15,9,false,(437847/500000)⟩, ⟨16,8,true,(221107/1000000)⟩, ⟨17,8,true,(223711/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(285727/1000000)), ((31/251),(112399/250000)), ((137533/200000),(220/251)), ((4519/10000),(72263/100000)), ((402499/500000),(220/251)), ((714273/1000000),(220/251)), ((28461/62500),(345217/500000)), ((4357/20000),(24719/50000)), ((223711/500000),(157983/250000)), ((84629/125000),(430771/500000)), ((41889/50000),1), ((31/251),(476693/1000000)), ((31/251),(36499/200000)), ((860639/1000000),1)]
def cutGroup3 : List Cut := [⟨18,9,true,(617609/1000000)⟩, ⟨19,9,false,(430771/500000)⟩, ⟨20,6,false,(710489/1000000)⟩, ⟨21,6,false,(345217/500000)⟩, ⟨22,9,true,(159387/250000)⟩, ⟨23,8,false,(157983/250000)⟩, ⟨23,9,true,(84629/125000)⟩, ⟨24,7,false,(24719/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(285727/1000000)), ((31/251),(112399/250000)), ((402499/500000),(422387/500000)), ((75053/125000),(72263/100000)), ((402499/500000),(220/251)), ((714273/1000000),(220/251)), ((117913/250000),(345217/500000)), ((8577/31250),(24719/50000)), ((516299/1000000),(157983/250000)), ((685443/1000000),(430771/500000)), ((41889/50000),1), ((31/251),(15357/62500)), ((31/251),(36499/200000)), ((860639/1000000),1)]
def cutGroup4 : List Cut := [⟨25,6,true,(117913/250000)⟩, ⟨26,7,true,(8577/31250)⟩, ⟨27,8,true,(516299/1000000)⟩, ⟨27,9,true,(685443/1000000)⟩, ⟨28,2,true,(402499/500000)⟩, ⟨29,2,false,(422387/500000)⟩, ⟨29,3,true,(75053/125000)⟩, ⟨29,11,false,(15357/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1291/10000),(285727/1000000)), ((24881/200000),(112399/250000)), ((402499/500000),(422387/500000)), ((75053/125000),(72263/100000)), ((402499/500000),(422387/500000)), ((714273/1000000),(871061/1000000)), ((117913/250000),(345217/500000)), ((8577/31250),(24719/50000)), ((516299/1000000),(157983/250000)), ((708657/1000000),(430771/500000)), ((423387/500000),1), ((31/251),(15357/62500)), ((24881/200000),(36499/200000)), ((860639/1000000),1)]
def cutGroup5 : List Cut := [⟨30,4,false,(422387/500000)⟩, ⟨31,5,false,(871061/1000000)⟩, ⟨32,12,true,(24881/200000)⟩, ⟨33,1,true,(24881/200000)⟩, ⟨34,9,true,(708657/1000000)⟩, ⟨35,10,true,(210111/250000)⟩, ⟨36,10,true,(423387/500000)⟩, ⟨37,0,true,(1291/10000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((1291/10000),(4033/15625)), ((162463/1000000),(3343/8000)), ((402499/500000),(420693/500000)), ((613219/1000000),(72263/100000)), ((402499/500000),(422387/500000)), ((742049/1000000),(871061/1000000)), ((117913/250000),(345217/500000)), ((8577/31250),(24719/50000)), ((516299/1000000),(157983/250000)), ((708657/1000000),(430771/500000)), ((423387/500000),1), ((136301/1000000),(15357/62500)), ((125343/1000000),(36499/200000)), ((860639/1000000),1)]
def cutGroup6 : List Cut := [⟨38,1,true,(162463/1000000)⟩, ⟨2,0,false,(4033/15625)⟩, ⟨2,5,true,(742049/1000000)⟩, ⟨39,12,true,(125343/1000000)⟩, ⟨40,11,true,(136301/1000000)⟩, ⟨5,1,false,(3343/8000)⟩, ⟨6,2,false,(420693/500000)⟩, ⟨6,3,true,(613219/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((1291/10000),(4033/15625)), ((162463/1000000),(411891/1000000)), ((402499/500000),(420693/500000)), ((613219/1000000),(89629/125000)), ((815773/1000000),(422387/500000)), ((742049/1000000),(217683/250000)), ((117913/250000),(345217/500000)), ((8577/31250),(24719/50000)), ((516299/1000000),(157983/250000)), ((708657/1000000),(857343/1000000)), ((38819/40000),1), ((136301/1000000),(15357/62500)), ((125343/1000000),(75387/500000)), ((89041/100000),1)]
def cutGroup7 : List Cut := [⟨6,10,true,(38819/40000)⟩, ⟨7,3,false,(89629/125000)⟩, ⟨8,4,true,(815773/1000000)⟩, ⟨8,12,false,(75387/500000)⟩, ⟨11,5,false,(217683/250000)⟩, ⟨11,13,true,(89041/100000)⟩, ⟨41,1,false,(411891/1000000)⟩, ⟨19,9,false,(857343/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((1291/10000),(4033/15625)), ((162463/1000000),(411891/1000000)), ((402499/500000),(420693/500000)), ((613219/1000000),(89629/125000)), ((815773/1000000),(422387/500000)), ((742049/1000000),(217683/250000)), ((124479/250000),(657/1000)), ((56853/200000),(466623/1000000)), ((516299/1000000),(599611/1000000)), ((385727/500000),(857343/1000000)), ((38819/40000),1), ((136301/1000000),(15357/62500)), ((125343/1000000),(75387/500000)), ((89041/100000),1)]
def cutGroup8 : List Cut := [⟨20,6,false,(665859/1000000)⟩, ⟨21,6,false,(657/1000)⟩, ⟨42,6,true,(124479/250000)⟩, ⟨43,7,true,(56853/200000)⟩, ⟨22,9,true,(753637/1000000)⟩, ⟨23,8,false,(599611/1000000)⟩, ⟨23,9,true,(385727/500000)⟩, ⟨24,7,false,(466623/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((136981/1000000),(4033/15625)), ((162463/1000000),(411891/1000000)), ((815773/1000000),(83967/100000)), ((613219/1000000),(89629/125000)), ((815773/1000000),(420693/500000)), ((742049/1000000),(217683/250000)), ((138317/250000),(657/1000)), ((82681/250000),(466623/1000000)), ((265503/500000),(599611/1000000)), ((385727/500000),(857343/1000000)), ((38819/40000),1), ((136981/1000000),(15357/62500)), ((125343/1000000),(75387/500000)), ((89041/100000),1)]
def cutGroup9 : List Cut := [⟨25,6,true,(138317/250000)⟩, ⟨25,7,true,(82681/250000)⟩, ⟨27,8,true,(265503/500000)⟩, ⟨28,2,true,(815773/1000000)⟩, ⟨28,4,false,(420693/500000)⟩, ⟨44,0,true,(136981/1000000)⟩, ⟨45,11,true,(136981/1000000)⟩, ⟨29,2,false,(83967/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((136981/1000000),(252991/1000000)), ((162463/1000000),(411891/1000000)), ((815773/1000000),(83967/100000)), ((10028/15625),(89629/125000)), ((815773/1000000),(83967/100000)), ((376899/500000),(830233/1000000)), ((138317/250000),(657/1000)), ((82681/250000),(466623/1000000)), ((265503/500000),(599611/1000000)), ((385727/500000),(857343/1000000)), ((38819/40000),1), ((136981/1000000),(212221/1000000)), ((25381/200000),(75387/500000)), ((89041/100000),1)]
def cutGroup10 : List Cut := [⟨29,3,true,(10028/15625)⟩, ⟨29,11,false,(212221/1000000)⟩, ⟨30,4,false,(83967/100000)⟩, ⟨31,5,false,(54363/62500)⟩, ⟨32,0,false,(252991/1000000)⟩, ⟨32,5,true,(376899/500000)⟩, ⟨32,12,true,(25381/200000)⟩, ⟨46,5,false,(830233/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((8583/62500),(26677/125000)), ((55877/250000),(411891/1000000)), ((815773/1000000),(83967/100000)), ((10028/15625),(89629/125000)), ((815773/1000000),(83967/100000)), ((150829/200000),(830233/1000000)), ((138317/250000),(657/1000)), ((82681/250000),(466623/1000000)), ((265503/500000),(599611/1000000)), ((385727/500000),(857343/1000000)), ((38819/40000),1), ((136981/1000000),(212221/1000000)), ((134217/1000000),(75387/500000)), ((920523/1000000),1)]
def cutGroup11 : List Cut := [⟨46,13,true,(920523/1000000)⟩, ⟨37,0,true,(8583/62500)⟩, ⟨38,1,true,(55877/250000)⟩, ⟨2,0,false,(106779/500000)⟩, ⟨2,5,true,(754003/1000000)⟩, ⟨39,0,false,(26677/125000)⟩, ⟨39,5,true,(150829/200000)⟩, ⟨39,12,true,(134217/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((8583/62500),(26677/125000)), ((55877/250000),(50181/125000)), ((815773/1000000),(417859/500000)), ((131149/200000),(142897/200000)), ((827569/1000000),(83967/100000)), ((150829/200000),(830233/1000000)), ((138317/250000),(657/1000)), ((82681/250000),(466623/1000000)), ((265503/500000),(599611/1000000)), ((385727/500000),(857343/1000000)), ((984253/1000000),1), ((75467/500000),(212221/1000000)), ((134217/1000000),(14567/100000)), ((920523/1000000),1)]
def cutGroup12 : List Cut := [⟨40,1,false,(50181/125000)⟩, ⟨40,11,true,(75467/500000)⟩, ⟨6,2,false,(417859/500000)⟩, ⟨6,3,true,(131149/200000)⟩, ⟨6,10,true,(984253/1000000)⟩, ⟨7,3,false,(142897/200000)⟩, ⟨8,4,true,(827569/1000000)⟩, ⟨8,12,false,(14567/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((8583/62500),(26677/125000)), ((55877/250000),(50181/125000)), ((815773/1000000),(417859/500000)), ((41197/62500),(142897/200000)), ((827569/1000000),(83967/100000)), ((150829/200000),(830233/1000000)), ((138317/250000),(632253/1000000)), ((82681/250000),(437219/1000000)), ((265503/500000),(576969/1000000)), ((396819/500000),(42043/50000)), ((984253/1000000),1), ((75467/500000),(100607/500000)), ((134217/1000000),(14567/100000)), ((920523/1000000),1)]
def cutGroup13 : List Cut := [⟨9,3,true,(41197/62500)⟩, ⟨9,11,false,(100607/500000)⟩, ⟨19,9,false,(42043/50000)⟩, ⟨20,6,false,(632253/1000000)⟩, ⟨22,9,true,(395093/500000)⟩, ⟨23,8,false,(576969/1000000)⟩, ⟨23,9,true,(396819/500000)⟩, ⟨24,7,false,(437219/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((8583/62500),(26677/125000)), ((55877/250000),(198391/500000)), ((827569/1000000),(417859/500000)), ((41197/62500),(142897/200000)), ((827569/1000000),(417859/500000)), ((150829/200000),(830233/1000000)), ((118617/200000),(632253/1000000)), ((192159/500000),(437219/1000000)), ((280589/500000),(576969/1000000)), ((204883/250000),(42043/50000)), ((984253/1000000),1), ((75467/500000),(100607/500000)), ((134217/1000000),(14567/100000)), ((920523/1000000),(61337/62500))]
def cutGroup14 : List Cut := [⟨47,1,false,(198391/500000)⟩, ⟨25,6,true,(118617/200000)⟩, ⟨25,7,true,(192159/500000)⟩, ⟨27,8,true,(280589/500000)⟩, ⟨27,9,true,(204883/250000)⟩, ⟨27,13,false,(61337/62500)⟩, ⟨28,2,true,(827569/1000000)⟩, ⟨28,4,false,(417859/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def box15 : Box := [((37977/250000),(47951/250000)), ((55877/250000),(93381/250000)), ((827569/1000000),(83469/100000)), ((345627/500000),(142897/200000)), ((827569/1000000),(83469/100000)), ((150829/200000),(830233/1000000)), ((118617/200000),(632253/1000000)), ((192159/500000),(437219/1000000)), ((280589/500000),(576969/1000000)), ((204883/250000),(42043/50000)), ((984253/1000000),1), ((37977/250000),(175139/1000000)), ((134217/1000000),(14567/100000)), ((920523/1000000),(61337/62500))]
def cutGroup15 : List Cut := [⟨44,0,true,(37977/250000)⟩, ⟨45,1,false,(93381/250000)⟩, ⟨45,11,true,(37977/250000)⟩, ⟨29,2,false,(83469/100000)⟩, ⟨29,3,true,(345627/500000)⟩, ⟨29,11,false,(175139/1000000)⟩, ⟨30,4,false,(83469/100000)⟩, ⟨32,0,false,(47951/250000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some box15 := by
  decide +kernel

def cutGroup16 : List Cut := [⟨32,5,true,(790337/1000000)⟩, ⟨32,12,true,(68551/500000)⟩]
theorem cutCheck16 : refineBox coordinateFactors box15 cutGroup16 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck16
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor46.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor46 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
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
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  exact coordinate_false p hbox hs hstate84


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
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRpmmpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmp
