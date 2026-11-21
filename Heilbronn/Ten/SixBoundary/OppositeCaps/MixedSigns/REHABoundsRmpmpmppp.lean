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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpmpm

/-! The scalar contradiction of the HA/RE route BoundsRmpmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmppp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((20081660070627/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((171712991585511/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-9105231031189/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((2771153405249/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-519/20000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,7,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1981170405249/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,7,2) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52446298963/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52446298963/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 68, 63], ⟨356, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [8, 64, 58], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [79, 63, 77, 69, 16], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [74, 66, 73, 68, 15], ⟨36, true, (145209/1000000)⟩⟩, ⟨.polynomial 4, [69, 65, 68, 67, 16], ⟨68, true, (68411/500000)⟩⟩, ⟨.polynomial 5, [82, 36, 75, 57, 10], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 6, [75, 23, 65, 40, 14], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 7, [57, 36, 51, 44, 11], ⟨146, true, (149273/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (149273/1000000)⟩, ⟨139, true, (2279/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (68411/500000)⟩, ⟨36, true, (145209/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨568, false, (138099/200000)⟩, ⟨356, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 30, 69, 43, 18], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 9, [41, 56, 33, 60, 39, 58, 15], ⟨579, true, (1031/10000)⟩⟩, ⟨.polynomial 10, [76, 50, 32, 82, 71, 59, 20], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 11, [49, 8, 77, 63, 81, 59, 26], ⟨258, true, (139539/500000)⟩⟩, ⟨.polynomial 12, [46, 53, 41, 57, 45, 54, 15], ⟨156, true, (2099/15625)⟩⟩, ⟨.polynomial 13, [71, 4, 29, 83, 8, 45, 12], ⟨78, true, (125061/1000000)⟩⟩, ⟨.polynomial 14, [64, 46, 57, 52, 63, 48, 19], ⟨147, true, (176599/1000000)⟩⟩, ⟨.polynomial 15, [64, 45, 54, 53, 62, 47, 20], ⟨479, true, (114679/1000000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (114679/1000000)⟩, ⟨147, true, (176599/1000000)⟩, ⟨78, true, (125061/1000000)⟩, ⟨156, true, (2099/15625)⟩, ⟨258, true, (139539/500000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨579, true, (1031/10000)⟩, ⟨358, true, (97719/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 45, 81, 70, 89, 53, 29], ⟨246, true, (69211/500000)⟩⟩, ⟨.polynomial 17, [83, 46, 80, 54, 82, 51, 30], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 18, [81, 46, 76, 52, 80, 47, 31], ⟨567, true, (25411/200000)⟩⟩, ⟨.polynomial 19, [2, 12, 60, 56, 66, 48, 23], ⟨469, true, (2757/20000)⟩⟩, ⟨.polynomial 20, [66, 13, 61, 54, 65, 49, 24], ⟨569, true, (130007/1000000)⟩⟩, ⟨.polynomial 21, [96, 40, 9, 86, 18, 3, 28], ⟨246, true, (140633/1000000)⟩⟩, ⟨.polynomial 22, [99, 45, 92, 71, 97, 58, 27], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 23, [93, 39, 14, 81, 17, 4, 30], ⟨367, true, (49047/500000)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (49047/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨246, true, (140633/1000000)⟩, ⟨569, true, (130007/1000000)⟩, ⟨469, true, (2757/20000)⟩, ⟨567, true, (25411/200000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨246, true, (69211/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [94, 40, 56, 19, 86, 51, 22], ⟨37, true, (149477/1000000)⟩⟩, ⟨.polynomial 25, [0, 2, 61], ⟨34, true, (46767/125000)⟩⟩, ⟨.polynomial 26, [22, 86, 55], ⟨13, true, (331209/1000000)⟩⟩, ⟨.polynomial 27, [92, 90, 9], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 28, [5, 14, 46], ⟨48, true, (8743/25000)⟩⟩, ⟨.polynomial 29, [92, 87, 10], ⟨57, true, (62611/200000)⟩⟩, ⟨.polynomial 30, [83, 19, 62], ⟨235, true, (317659/1000000)⟩⟩, ⟨.polynomial 31, [9, 72, 11], ⟨249, true, (371483/1000000)⟩⟩]
def state3 : List Endpoint := [⟨249, true, (371483/1000000)⟩, ⟨235, true, (317659/1000000)⟩, ⟨57, true, (62611/200000)⟩, ⟨48, true, (8743/25000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨13, true, (331209/1000000)⟩, ⟨34, true, (46767/125000)⟩, ⟨37, true, (149477/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [78, 73, 11], ⟨259, true, (316007/1000000)⟩⟩, ⟨.polynomial 33, [69, 57, 17], ⟨349, true, (300679/1000000)⟩⟩, ⟨.polynomial 34, [66, 10, 15], ⟨356, true, (318149/1000000)⟩⟩, ⟨.polynomial 35, [67, 59, 25], ⟨359, true, (2891/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 1, 99, 32, 95, 29, 53], ⟨169, true, (47611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [51, 69, 7, 12, 98, 28], ⟨578, true, (54269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 70, 8, 13, 97, 31, 55], ⟨179, true, (50241/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [51, 21, 102, 104, 13, 109], ⟨36, true, (751/5000)⟩⟩]
def state4 : List Endpoint := [⟨36, true, (751/5000)⟩, ⟨179, true, (50241/500000)⟩, ⟨578, true, (54269/500000)⟩, ⟨169, true, (47611/500000)⟩, ⟨359, true, (2891/10000)⟩, ⟨356, true, (318149/1000000)⟩, ⟨349, true, (300679/1000000)⟩, ⟨259, true, (316007/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨36, true, (751/5000)⟩, ⟨179, true, (50241/500000)⟩, ⟨578, true, (54269/500000)⟩, ⟨169, true, (47611/500000)⟩, ⟨359, true, (2891/10000)⟩, ⟨356, true, (318149/1000000)⟩, ⟨349, true, (300679/1000000)⟩, ⟨259, true, (316007/1000000)⟩, ⟨249, true, (371483/1000000)⟩, ⟨235, true, (317659/1000000)⟩, ⟨57, true, (62611/200000)⟩, ⟨48, true, (8743/25000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨13, true, (331209/1000000)⟩, ⟨367, true, (49047/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨246, true, (140633/1000000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨479, true, (114679/1000000)⟩, ⟨147, true, (176599/1000000)⟩, ⟨78, true, (125061/1000000)⟩, ⟨156, true, (2099/15625)⟩, ⟨257, true, (131659/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨28, true, (103239/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 22, 24, 25, 26, 27, 29, 31, 32, 34, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 92, 95, 96, 99, 100, 101, 103, 105, 110, 112, 113, 114, 115, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [39, 17, 76, 77, 11, 75], ⟨68, true, (146767/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [40, 18, 77, 78, 84, 72, 10], ⟨236, true, (75373/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [41, 19, 78, 79, 43, 62], ⟨356, false, (612623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [42, 20, 79, 80, 37, 51], ⟨568, false, (616913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [42, 28, 78, 81, 83, 72, 69], ⟨267, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [39, 7, 25, 15, 88, 14, 75], ⟨237, true, (25011/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [39, 64, 74, 0, 88, 84, 18], ⟨57, true, (35559/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [40, 65, 75, 1, 87, 7, 84], ⟨67, true, (5053/50000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (5053/50000)⟩, ⟨57, true, (35559/100000)⟩, ⟨237, true, (25011/200000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨236, true, (75373/500000)⟩, ⟨68, true, (146767/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [41, 66, 76, 2, 75, 13, 25], ⟨567, true, (142837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [42, 67, 77, 3, 16, 13, 56], ⟨579, true, (19007/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [41, 64, 76, 8, 18, 16, 56], ⟨469, true, (32301/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [42, 65, 77, 9, 18, 15, 55], ⟨569, true, (19007/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [43, 66, 78, 10, 73, 62, 13], ⟨679, true, (60459/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [43, 65, 76, 11, 94, 26, 86], ⟨16, true, (6121/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [43, 35, 80, 81, 82, 63, 33], ⟨467, true, (12801/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 33, 65, 73, 69, 39, 18], ⟨167, true, (99583/1000000)⟩⟩]
def state6 : List Endpoint := [⟨167, true, (99583/1000000)⟩, ⟨467, true, (12801/125000)⟩, ⟨16, true, (6121/50000)⟩, ⟨679, true, (60459/500000)⟩, ⟨569, true, (19007/125000)⟩, ⟨469, true, (32301/200000)⟩, ⟨579, true, (19007/125000)⟩, ⟨567, true, (142837/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 7, 30, 71, 73, 64, 61], ⟨478, true, (24247/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [13, 60, 19, 8, 99, 97, 43], ⟨27, true, (12341/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [14, 61, 20, 9, 96, 18, 43], ⟨37, true, (49123/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [15, 62, 21, 10, 94, 18], ⟨78, true, (65221/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [16, 63, 22, 11, 29, 18, 90], ⟨237, true, (137027/1000000)⟩⟩, ⟨.polynomial 36, [13, 35], ⟨35, true, (176501/250000)⟩⟩, ⟨.polynomial 37, [14, 65], ⟨58, true, (70091/100000)⟩⟩, ⟨.polynomial 38, [4, 38, 81], ⟨34, true, (421151/1000000)⟩⟩]
def state7 : List Endpoint := [⟨34, true, (421151/1000000)⟩, ⟨58, true, (70091/100000)⟩, ⟨35, true, (176501/250000)⟩, ⟨237, true, (137027/1000000)⟩, ⟨78, true, (65221/500000)⟩, ⟨37, true, (49123/250000)⟩, ⟨27, true, (12341/100000)⟩, ⟨478, true, (24247/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [24, 10, 78], ⟨13, true, (18281/50000)⟩⟩, ⟨.polynomial 40, [40, 5, 8], ⟨48, true, (47917/125000)⟩⟩, ⟨.polynomial 41, [103, 98, 15], ⟨49, true, (69501/200000)⟩⟩, ⟨.polynomial 42, [6, 49, 82], ⟨235, true, (180843/500000)⟩⟩, ⟨.polynomial 43, [44, 91, 17], ⟨249, true, (197569/500000)⟩⟩, ⟨.polynomial 44, [51, 91, 31], ⟨258, true, (333197/1000000)⟩⟩, ⟨.polynomial 45, [97, 93, 18], ⟨259, true, (42257/125000)⟩⟩, ⟨.polynomial 46, [97, 26, 15], ⟨127, true, (61711/200000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (61711/200000)⟩, ⟨259, true, (42257/125000)⟩, ⟨258, true, (333197/1000000)⟩, ⟨249, true, (197569/500000)⟩, ⟨235, true, (180843/500000)⟩, ⟨49, true, (69501/200000)⟩, ⟨48, true, (47917/125000)⟩, ⟨13, true, (18281/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨127, true, (61711/200000)⟩, ⟨259, true, (42257/125000)⟩, ⟨258, true, (333197/1000000)⟩, ⟨249, true, (197569/500000)⟩, ⟨235, true, (180843/500000)⟩, ⟨49, true, (69501/200000)⟩, ⟨48, true, (47917/125000)⟩, ⟨13, true, (18281/50000)⟩, ⟨34, true, (421151/1000000)⟩, ⟨58, true, (70091/100000)⟩, ⟨35, true, (176501/250000)⟩, ⟨237, true, (137027/1000000)⟩, ⟨37, true, (49123/250000)⟩, ⟨27, true, (12341/100000)⟩, ⟨478, true, (24247/200000)⟩, ⟨467, true, (12801/125000)⟩, ⟨16, true, (6121/50000)⟩, ⟨679, true, (60459/500000)⟩, ⟨579, true, (19007/125000)⟩, ⟨567, true, (142837/1000000)⟩, ⟨67, true, (5053/50000)⟩, ⟨57, true, (35559/100000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨169, true, (47611/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨367, true, (49047/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 35, 44, 46, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 95, 96, 98, 99, 100, 101, 102, 104, 105, 108, 109, 112, 113, 114, 115] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [22, 61, 17], ⟨279, true, (32989/100000)⟩⟩, ⟨.polynomial 48, [57, 28, 20], ⟨356, true, (333931/1000000)⟩⟩, ⟨.polynomial 49, [58, 54, 20], ⟨359, true, (42257/125000)⟩⟩, ⟨.polynomial 50, [18, 17, 49], ⟨468, true, (316643/1000000)⟩⟩, ⟨.polynomial 2, [79, 13, 78, 33, 48], ⟨28, true, (105309/1000000)⟩⟩, ⟨.polynomial 3, [13, 75, 15, 76, 47], ⟨36, true, (158499/1000000)⟩⟩, ⟨.polynomial 4, [77, 15, 12, 76, 48], ⟨68, true, (30493/200000)⟩⟩, ⟨.polynomial 5, [82, 35, 17, 74, 42], ⟨38, true, (49633/500000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (49633/500000)⟩, ⟨68, true, (30493/200000)⟩, ⟨36, true, (158499/1000000)⟩, ⟨28, true, (105309/1000000)⟩, ⟨468, true, (316643/1000000)⟩, ⟨359, true, (42257/125000)⟩, ⟨356, true, (333931/1000000)⟩, ⟨279, true, (32989/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [29, 36, 17, 64, 52], ⟨578, true, (114013/1000000)⟩⟩, ⟨.polynomial 6, [16, 56, 78, 66, 47], ⟨139, true, (31539/250000)⟩⟩, ⟨.polynomial 8, [2, 60, 19, 68, 50], ⟨358, true, (24707/250000)⟩⟩, ⟨.polynomial 52, [66, 16, 36, 19, 1, 82, 52], ⟨369, true, (111759/1000000)⟩⟩, ⟨.polynomial 53, [72, 25, 38, 23, 22, 77, 57], ⟨257, true, (158839/1000000)⟩⟩, ⟨.polynomial 12, [70, 74, 68, 14, 11, 75, 46], ⟨156, true, (74207/500000)⟩⟩, ⟨.polynomial 13, [34, 3, 60, 24, 7, 70, 38], ⟨78, true, (146623/1000000)⟩⟩, ⟨.polynomial 14, [81, 71, 15, 75, 80, 72, 50], ⟨147, true, (90723/500000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (90723/500000)⟩, ⟨78, true, (146623/1000000)⟩, ⟨156, true, (74207/500000)⟩, ⟨257, true, (158839/1000000)⟩, ⟨369, true, (111759/1000000)⟩, ⟨358, true, (24707/250000)⟩, ⟨139, true, (31539/250000)⟩, ⟨578, true, (114013/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [81, 13, 15, 76, 19, 72, 51], ⟨479, true, (18083/125000)⟩⟩, ⟨.polynomial 17, [43, 72, 87, 76, 88, 74, 60], ⟨456, true, (25257/125000)⟩⟩, ⟨.polynomial 18, [88, 72, 38, 75, 39, 73, 61], ⟨567, true, (36079/250000)⟩⟩, ⟨.polynomial 54, [45, 72, 69, 31, 25, 75, 56], ⟨347, true, (101267/1000000)⟩⟩, ⟨.polynomial 21, [94, 16, 22, 91, 15, 2, 57], ⟨246, true, (80211/500000)⟩⟩, ⟨.polynomial 22, [96, 72, 31, 86, 95, 1, 56], ⟨47, true, (27241/200000)⟩⟩, ⟨.polynomial 23, [32, 68, 11, 42, 14, 3, 59], ⟨367, true, (102649/1000000)⟩⟩, ⟨.polynomial 55, [98, 14, 27, 8, 97, 76, 67], ⟨278, true, (25551/250000)⟩⟩]
def state11 : List Endpoint := [⟨278, true, (25551/250000)⟩, ⟨367, true, (102649/1000000)⟩, ⟨47, true, (27241/200000)⟩, ⟨246, true, (80211/500000)⟩, ⟨347, true, (101267/1000000)⟩, ⟨567, true, (36079/250000)⟩, ⟨456, true, (25257/125000)⟩, ⟨479, true, (18083/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 25, [36, 2, 4], ⟨34, true, (108491/250000)⟩⟩, ⟨.polynomial 26, [19, 41, 80], ⟨13, true, (373919/1000000)⟩⟩, ⟨.polynomial 27, [97, 96, 8], ⟨45, true, (48507/125000)⟩⟩, ⟨.polynomial 56, [38, 92, 7], ⟨234, true, (165647/500000)⟩⟩, ⟨.polynomial 30, [39, 15, 84], ⟨235, true, (194433/500000)⟩⟩, ⟨.polynomial 33, [9, 81, 12], ⟨349, true, (338931/1000000)⟩⟩, ⟨.polynomial 34, [86, 7, 11], ⟨356, true, (67993/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 0, 101, 25, 100, 21, 78], ⟨169, true, (48259/500000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (48259/500000)⟩, ⟨356, true, (67993/200000)⟩, ⟨349, true, (338931/1000000)⟩, ⟨235, true, (194433/500000)⟩, ⟨234, true, (165647/500000)⟩, ⟨45, true, (48507/125000)⟩, ⟨13, true, (373919/1000000)⟩, ⟨34, true, (108491/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [76, 88, 53, 44, 41, 21], ⟨578, true, (114463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 89, 54, 45, 102, 23, 80], ⟨179, true, (106451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [77, 89, 50, 28, 39, 4, 82], ⟨469, true, (174479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [77, 17, 105, 106, 10, 45], ⟨36, true, (160301/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [78, 18, 106, 107, 111, 8, 7], ⟨236, true, (168113/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [76, 2, 105, 108, 50, 102, 36], ⟨267, true, (63041/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 5, 23, 59, 113, 9, 105], ⟨237, true, (142493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [75, 19, 104, 0, 113, 49, 12], ⟨57, true, (72543/200000)⟩⟩]
def state13 : List Endpoint := [⟨57, true, (72543/200000)⟩, ⟨237, true, (142493/1000000)⟩, ⟨267, true, (63041/500000)⟩, ⟨236, true, (168113/1000000)⟩, ⟨36, true, (160301/1000000)⟩, ⟨469, true, (174479/1000000)⟩, ⟨179, true, (106451/1000000)⟩, ⟨578, true, (114463/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨57, true, (72543/200000)⟩, ⟨237, true, (142493/1000000)⟩, ⟨267, true, (63041/500000)⟩, ⟨236, true, (168113/1000000)⟩, ⟨36, true, (160301/1000000)⟩, ⟨469, true, (174479/1000000)⟩, ⟨179, true, (106451/1000000)⟩, ⟨578, true, (114463/1000000)⟩, ⟨169, true, (48259/500000)⟩, ⟨356, true, (67993/200000)⟩, ⟨235, true, (194433/500000)⟩, ⟨45, true, (48507/125000)⟩, ⟨13, true, (373919/1000000)⟩, ⟨278, true, (25551/250000)⟩, ⟨367, true, (102649/1000000)⟩, ⟨47, true, (27241/200000)⟩, ⟨246, true, (80211/500000)⟩, ⟨347, true, (101267/1000000)⟩, ⟨456, true, (25257/125000)⟩, ⟨147, true, (90723/500000)⟩, ⟨78, true, (146623/1000000)⟩, ⟨156, true, (74207/500000)⟩, ⟨257, true, (158839/1000000)⟩, ⟨369, true, (111759/1000000)⟩, ⟨358, true, (24707/250000)⟩, ⟨38, true, (49633/500000)⟩, ⟨468, true, (316643/1000000)⟩, ⟨359, true, (42257/125000)⟩, ⟨279, true, (32989/100000)⟩, ⟨259, true, (42257/125000)⟩, ⟨35, true, (176501/250000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 36, 37, 39, 41, 50, 63, 64, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [39, 17, 67, 1, 74, 4, 73], ⟨67, true, (102483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [40, 18, 68, 2, 67, 10, 19], ⟨567, true, (30269/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [41, 19, 69, 3, 31, 29, 54], ⟨579, true, (165131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [40, 60, 68, 6, 32, 30, 53], ⟨569, true, (81031/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [41, 61, 69, 7, 32, 59, 10], ⟨679, true, (64903/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 28, 68, 8, 80, 17, 76], ⟨16, true, (25539/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [41, 27, 71, 72, 73, 60, 25], ⟨467, true, (51477/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [39, 5, 21, 65, 84, 83, 81], ⟨27, true, (24833/200000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (24833/200000)⟩, ⟨467, true, (51477/500000)⟩, ⟨16, true, (25539/200000)⟩, ⟨679, true, (64903/500000)⟩, ⟨569, true, (81031/500000)⟩, ⟨579, true, (165131/1000000)⟩, ⟨567, true, (30269/200000)⟩, ⟨67, true, (102483/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [40, 6, 22, 66, 68, 61, 34], ⟨478, true, (2539/20000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [42, 6, 64, 67, 66, 30, 17], ⟨167, true, (50139/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [41, 59, 17, 8, 40, 14, 35], ⟨37, true, (25257/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [42, 60, 18, 9, 21, 14, 80], ⟨237, true, (75769/500000)⟩⟩, ⟨.polynomial 36, [11, 26], ⟨35, true, (355991/500000)⟩⟩, ⟨.polynomial 37, [12, 62], ⟨58, true, (702333/1000000)⟩⟩, ⟨.polynomial 38, [3, 29, 31], ⟨34, true, (54941/125000)⟩⟩, ⟨.polynomial 39, [19, 9, 72], ⟨13, true, (95249/250000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (95249/250000)⟩, ⟨34, true, (54941/125000)⟩, ⟨58, true, (702333/1000000)⟩, ⟨35, true, (355991/500000)⟩, ⟨237, true, (75769/500000)⟩, ⟨37, true, (25257/125000)⟩, ⟨167, true, (50139/500000)⟩, ⟨478, true, (2539/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [31, 36, 7], ⟨48, true, (204889/500000)⟩⟩, ⟨.polynomial 41, [90, 87, 22], ⟨49, true, (360479/1000000)⟩⟩, ⟨.polynomial 42, [6, 40, 76], ⟨235, true, (403377/1000000)⟩⟩, ⟨.polynomial 43, [35, 82, 24], ⟨249, true, (427901/1000000)⟩⟩, ⟨.polynomial 44, [42, 33, 27], ⟨258, true, (187753/500000)⟩⟩, ⟨.polynomial 45, [87, 84, 17], ⟨259, true, (174031/500000)⟩⟩, ⟨.polynomial 46, [87, 24, 12], ⟨127, true, (998/3125)⟩⟩, ⟨.polynomial 47, [25, 86, 18], ⟨279, true, (43611/125000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (43611/125000)⟩, ⟨127, true, (998/3125)⟩, ⟨259, true, (174031/500000)⟩, ⟨258, true, (187753/500000)⟩, ⟨249, true, (427901/1000000)⟩, ⟨235, true, (403377/1000000)⟩, ⟨49, true, (360479/1000000)⟩, ⟨48, true, (204889/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [82, 38, 22], ⟨356, true, (173497/500000)⟩⟩, ⟨.polynomial 49, [83, 80, 22], ⟨359, true, (351131/1000000)⟩⟩, ⟨.polynomial 50, [19, 17, 75], ⟨468, true, (40363/125000)⟩⟩, ⟨.polynomial 2, [104, 13, 103, 52, 74], ⟨28, true, (53059/500000)⟩⟩, ⟨.polynomial 3, [13, 100, 15, 101, 73], ⟨36, true, (40481/250000)⟩⟩, ⟨.polynomial 4, [102, 15, 12, 101, 74], ⟨68, true, (4887/31250)⟩⟩, ⟨.polynomial 5, [107, 54, 17, 99, 68], ⟨38, true, (100141/1000000)⟩⟩, ⟨.polynomial 51, [31, 55, 17, 89, 78], ⟨578, true, (57709/500000)⟩⟩]
def state17 : List Endpoint := [⟨578, true, (57709/500000)⟩, ⟨38, true, (100141/1000000)⟩, ⟨68, true, (4887/31250)⟩, ⟨36, true, (40481/250000)⟩, ⟨28, true, (53059/500000)⟩, ⟨468, true, (40363/125000)⟩, ⟨359, true, (351131/1000000)⟩, ⟨356, true, (173497/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨578, true, (57709/500000)⟩, ⟨38, true, (100141/1000000)⟩, ⟨68, true, (4887/31250)⟩, ⟨36, true, (40481/250000)⟩, ⟨28, true, (53059/500000)⟩, ⟨468, true, (40363/125000)⟩, ⟨359, true, (351131/1000000)⟩, ⟨356, true, (173497/500000)⟩, ⟨279, true, (43611/125000)⟩, ⟨127, true, (998/3125)⟩, ⟨259, true, (174031/500000)⟩, ⟨258, true, (187753/500000)⟩, ⟨249, true, (427901/1000000)⟩, ⟨235, true, (403377/1000000)⟩, ⟨49, true, (360479/1000000)⟩, ⟨48, true, (204889/500000)⟩, ⟨13, true, (95249/250000)⟩, ⟨34, true, (54941/125000)⟩, ⟨58, true, (702333/1000000)⟩, ⟨35, true, (355991/500000)⟩, ⟨237, true, (75769/500000)⟩, ⟨37, true, (25257/125000)⟩, ⟨27, true, (24833/200000)⟩, ⟨16, true, (25539/200000)⟩, ⟨567, true, (30269/200000)⟩, ⟨67, true, (102483/1000000)⟩, ⟨57, true, (72543/200000)⟩, ⟨169, true, (48259/500000)⟩, ⟨45, true, (48507/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 30, 31, 32, 40, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 6, [16, 48, 69, 57, 39], ⟨139, true, (128323/1000000)⟩⟩, ⟨.polynomial 8, [2, 52, 19, 59, 42], ⟨358, true, (99111/1000000)⟩⟩, ⟨.polynomial 52, [57, 16, 29, 19, 1, 73, 44], ⟨369, true, (116709/1000000)⟩⟩, ⟨.polynomial 53, [63, 25, 31, 23, 22, 68, 49], ⟨257, true, (843/5000)⟩⟩, ⟨.polynomial 12, [61, 65, 59, 14, 11, 66, 38], ⟨156, true, (151263/1000000)⟩⟩, ⟨.polynomial 13, [30, 3, 52, 24, 7, 61, 35], ⟨78, true, (148403/1000000)⟩⟩, ⟨.polynomial 14, [72, 62, 15, 66, 71, 63, 42], ⟨147, true, (91609/500000)⟩⟩, ⟨.polynomial 15, [72, 13, 15, 67, 19, 63, 43], ⟨479, true, (153441/1000000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (153441/1000000)⟩, ⟨147, true, (91609/500000)⟩, ⟨78, true, (148403/1000000)⟩, ⟨156, true, (151263/1000000)⟩, ⟨257, true, (843/5000)⟩, ⟨369, true, (116709/1000000)⟩, ⟨358, true, (99111/1000000)⟩, ⟨139, true, (128323/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 17, [36, 63, 78, 67, 79, 65, 52], ⟨456, true, (101977/500000)⟩⟩, ⟨.polynomial 54, [37, 63, 60, 30, 24, 65, 47], ⟨347, true, (26523/250000)⟩⟩, ⟨.polynomial 21, [84, 15, 21, 81, 14, 1, 48], ⟨246, true, (4183/25000)⟩⟩, ⟨.polynomial 22, [86, 63, 30, 76, 85, 1, 47], ⟨47, true, (138731/1000000)⟩⟩, ⟨.polynomial 23, [31, 59, 10, 37, 13, 36, 50], ⟨367, true, (13053/125000)⟩⟩, ⟨.polynomial 55, [88, 13, 26, 7, 87, 67, 58], ⟨278, true, (110147/1000000)⟩⟩, ⟨.polynomial 25, [35, 2, 4], ⟨34, true, (446879/1000000)⟩⟩, ⟨.polynomial 26, [18, 38, 70], ⟨13, true, (382619/1000000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (382619/1000000)⟩, ⟨34, true, (446879/1000000)⟩, ⟨278, true, (110147/1000000)⟩, ⟨367, true, (13053/125000)⟩, ⟨47, true, (138731/1000000)⟩, ⟨246, true, (4183/25000)⟩, ⟨347, true, (26523/250000)⟩, ⟨456, true, (101977/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 27, [87, 86, 7], ⟨45, true, (194977/500000)⟩⟩, ⟨.polynomial 56, [37, 82, 7], ⟨234, true, (35063/100000)⟩⟩, ⟨.polynomial 30, [38, 14, 74], ⟨235, true, (206569/500000)⟩⟩, ⟨.polynomial 33, [9, 72, 11], ⟨349, true, (352533/1000000)⟩⟩, ⟨.polynomial 34, [76, 7, 44], ⟨356, true, (348769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 0, 91, 24, 90, 20, 69], ⟨169, true, (96747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [67, 78, 48, 43, 40, 20], ⟨578, true, (23107/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 79, 49, 44, 92, 22, 71], ⟨179, true, (107617/1000000)⟩⟩]
def state20 : List Endpoint := [⟨179, true, (107617/1000000)⟩, ⟨578, true, (23107/200000)⟩, ⟨169, true, (96747/1000000)⟩, ⟨356, true, (348769/1000000)⟩, ⟨349, true, (352533/1000000)⟩, ⟨235, true, (206569/500000)⟩, ⟨234, true, (35063/100000)⟩, ⟨45, true, (194977/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [68, 79, 47, 27, 38, 4, 73], ⟨469, true, (36181/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 16, 95, 96, 10, 44], ⟨36, true, (81479/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [69, 17, 96, 97, 101, 8, 7], ⟨236, true, (34849/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [67, 2, 95, 98, 49, 92, 35], ⟨267, true, (128621/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 18, 93, 48, 102, 47, 11], ⟨57, true, (365487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [66, 19, 94, 49, 101, 3, 100], ⟨67, true, (102857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [67, 20, 95, 50, 94, 9, 21], ⟨567, true, (38629/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [68, 21, 96, 51, 41, 37, 81], ⟨579, true, (85187/500000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (85187/500000)⟩, ⟨567, true, (38629/250000)⟩, ⟨67, true, (102857/1000000)⟩, ⟨57, true, (365487/1000000)⟩, ⟨267, true, (128621/1000000)⟩, ⟨236, true, (34849/200000)⟩, ⟨36, true, (81479/500000)⟩, ⟨469, true, (36181/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 87, 95, 5, 42, 38, 80], ⟨569, true, (82657/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 88, 96, 6, 41, 86, 9], ⟨679, true, (33229/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [68, 31, 95, 7, 107, 18, 103], ⟨16, true, (12877/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [68, 30, 98, 99, 100, 87, 28], ⟨467, true, (103153/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [66, 5, 23, 92, 111, 110, 108], ⟨27, true, (3897/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [67, 6, 24, 93, 95, 88, 42], ⟨478, true, (1279/10000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [69, 6, 91, 94, 93, 33, 16], ⟨167, true, (50329/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [68, 86, 16, 8, 58, 13, 40], ⟨37, true, (10207/50000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (10207/50000)⟩, ⟨167, true, (50329/500000)⟩, ⟨478, true, (1279/10000)⟩, ⟨27, true, (3897/31250)⟩, ⟨467, true, (103153/1000000)⟩, ⟨16, true, (12877/100000)⟩, ⟨679, true, (33229/250000)⟩, ⟨569, true, (82657/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨37, true, (10207/50000)⟩, ⟨167, true, (50329/500000)⟩, ⟨478, true, (1279/10000)⟩, ⟨27, true, (3897/31250)⟩, ⟨467, true, (103153/1000000)⟩, ⟨16, true, (12877/100000)⟩, ⟨679, true, (33229/250000)⟩, ⟨569, true, (82657/500000)⟩, ⟨579, true, (85187/500000)⟩, ⟨567, true, (38629/250000)⟩, ⟨67, true, (102857/1000000)⟩, ⟨57, true, (365487/1000000)⟩, ⟨267, true, (128621/1000000)⟩, ⟨236, true, (34849/200000)⟩, ⟨36, true, (81479/500000)⟩, ⟨469, true, (36181/200000)⟩, ⟨578, true, (23107/200000)⟩, ⟨169, true, (96747/1000000)⟩, ⟨235, true, (206569/500000)⟩, ⟨45, true, (194977/500000)⟩, ⟨278, true, (110147/1000000)⟩, ⟨367, true, (13053/125000)⟩, ⟨47, true, (138731/1000000)⟩, ⟨246, true, (4183/25000)⟩, ⟨347, true, (26523/250000)⟩, ⟨78, true, (148403/1000000)⟩, ⟨257, true, (843/5000)⟩, ⟨358, true, (99111/1000000)⟩, ⟨38, true, (100141/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 23, 26, 27, 28, 29, 30, 34, 36, 38, 41, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [29, 46, 16, 9, 18, 13, 66], ⟨237, true, (39119/250000)⟩⟩, ⟨.polynomial 36, [11, 22], ⟨35, true, (714131/1000000)⟩⟩, ⟨.polynomial 37, [12, 48], ⟨58, true, (702707/1000000)⟩⟩, ⟨.polynomial 38, [3, 25, 27], ⟨34, true, (448963/1000000)⟩⟩, ⟨.polynomial 39, [18, 9, 58], ⟨13, true, (48091/125000)⟩⟩, ⟨.polynomial 40, [27, 30, 7], ⟨48, true, (207517/500000)⟩⟩, ⟨.polynomial 41, [76, 73, 21], ⟨49, true, (73381/200000)⟩⟩, ⟨.polynomial 42, [6, 33, 62], ⟨235, true, (104519/250000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (104519/250000)⟩, ⟨49, true, (73381/200000)⟩, ⟨48, true, (207517/500000)⟩, ⟨13, true, (48091/125000)⟩, ⟨34, true, (448963/1000000)⟩, ⟨58, true, (702707/1000000)⟩, ⟨35, true, (714131/1000000)⟩, ⟨237, true, (39119/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [31, 68, 23], ⟨249, true, (17649/40000)⟩⟩, ⟨.polynomial 44, [35, 29, 25], ⟨258, true, (197141/500000)⟩⟩, ⟨.polynomial 45, [73, 70, 17], ⟨259, true, (175657/500000)⟩⟩, ⟨.polynomial 46, [73, 23, 12], ⟨127, true, (322279/1000000)⟩⟩, ⟨.polynomial 47, [24, 72, 18], ⟨279, true, (354537/1000000)⟩⟩, ⟨.polynomial 57, [37, 34, 17], ⟨346, true, (313669/1000000)⟩⟩, ⟨.polynomial 48, [69, 35, 23], ⟨356, true, (17597/50000)⟩⟩, ⟨.polynomial 49, [70, 67, 23], ⟨359, true, (178187/500000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (178187/500000)⟩, ⟨356, true, (17597/50000)⟩, ⟨346, true, (313669/1000000)⟩, ⟨279, true, (354537/1000000)⟩, ⟨127, true, (322279/1000000)⟩, ⟨259, true, (175657/500000)⟩, ⟨258, true, (197141/500000)⟩, ⟨249, true, (17649/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 50, [20, 18, 62], ⟨468, true, (324053/1000000)⟩⟩, ⟨.polynomial 2, [91, 14, 90, 45, 61], ⟨28, true, (26609/250000)⟩⟩, ⟨.polynomial 3, [14, 87, 16, 88, 60], ⟨36, true, (163553/1000000)⟩⟩, ⟨.polynomial 4, [89, 16, 13, 88, 61], ⟨68, true, (6287/40000)⟩⟩, ⟨.polynomial 5, [94, 47, 18, 86, 55], ⟨38, true, (100441/1000000)⟩⟩, ⟨.polynomial 51, [32, 48, 18, 76, 65], ⟨578, true, (7243/62500)⟩⟩, ⟨.polynomial 6, [17, 69, 90, 78, 60], ⟨139, true, (128849/1000000)⟩⟩, ⟨.polynomial 8, [2, 73, 20, 80, 63], ⟨358, true, (19839/200000)⟩⟩]
def state25 : List Endpoint := [⟨358, true, (19839/200000)⟩, ⟨139, true, (128849/1000000)⟩, ⟨578, true, (7243/62500)⟩, ⟨38, true, (100441/1000000)⟩, ⟨68, true, (6287/40000)⟩, ⟨36, true, (163553/1000000)⟩, ⟨28, true, (26609/250000)⟩, ⟨468, true, (324053/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [78, 17, 41, 20, 1, 94, 65], ⟨369, true, (59457/500000)⟩⟩, ⟨.polynomial 53, [84, 28, 44, 24, 23, 89, 70], ⟨257, true, (171579/1000000)⟩⟩, ⟨.polynomial 58, [84, 86, 80, 17, 12, 87, 59], ⟨146, true, (158653/1000000)⟩⟩, ⟨.polynomial 12, [83, 87, 81, 16, 12, 88, 60], ⟨156, true, (38069/250000)⟩⟩, ⟨.polynomial 13, [38, 4, 74, 26, 8, 83, 58], ⟨78, true, (37231/250000)⟩⟩, ⟨.polynomial 14, [94, 84, 17, 88, 93, 85, 64], ⟨147, true, (183697/1000000)⟩⟩, ⟨.polynomial 15, [94, 14, 17, 89, 21, 85, 65], ⟨479, true, (156661/1000000)⟩⟩, ⟨.polynomial 17, [50, 85, 100, 89, 101, 87, 74], ⟨456, true, (102111/500000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (102111/500000)⟩, ⟨479, true, (156661/1000000)⟩, ⟨147, true, (183697/1000000)⟩, ⟨78, true, (37231/250000)⟩, ⟨156, true, (38069/250000)⟩, ⟨146, true, (158653/1000000)⟩, ⟨257, true, (171579/1000000)⟩, ⟨369, true, (59457/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 54, [51, 85, 82, 32, 26, 87, 69], ⟨347, true, (107073/1000000)⟩⟩, ⟨.polynomial 21, [106, 16, 23, 103, 15, 1, 70], ⟨246, true, (33957/200000)⟩⟩, ⟨.polynomial 22, [108, 85, 32, 98, 107, 1, 69], ⟨47, true, (871/6250)⟩⟩, ⟨.polynomial 23, [33, 81, 11, 45, 14, 44, 72], ⟨367, true, (105119/1000000)⟩⟩, ⟨.polynomial 55, [110, 14, 28, 7, 109, 89, 80], ⟨278, true, (56467/500000)⟩⟩, ⟨.polynomial 25, [37, 2, 4], ⟨34, true, (450573/1000000)⟩⟩, ⟨.polynomial 26, [19, 43, 92], ⟨13, true, (385323/1000000)⟩⟩, ⟨.polynomial 27, [109, 108, 7], ⟨45, true, (195111/500000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (195111/500000)⟩, ⟨13, true, (385323/1000000)⟩, ⟨34, true, (450573/1000000)⟩, ⟨278, true, (56467/500000)⟩, ⟨367, true, (105119/1000000)⟩, ⟨47, true, (871/6250)⟩, ⟨246, true, (33957/200000)⟩, ⟨347, true, (107073/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨45, true, (195111/500000)⟩, ⟨13, true, (385323/1000000)⟩, ⟨34, true, (450573/1000000)⟩, ⟨278, true, (56467/500000)⟩, ⟨367, true, (105119/1000000)⟩, ⟨47, true, (871/6250)⟩, ⟨246, true, (33957/200000)⟩, ⟨347, true, (107073/1000000)⟩, ⟨456, true, (102111/500000)⟩, ⟨479, true, (156661/1000000)⟩, ⟨147, true, (183697/1000000)⟩, ⟨78, true, (37231/250000)⟩, ⟨156, true, (38069/250000)⟩, ⟨146, true, (158653/1000000)⟩, ⟨257, true, (171579/1000000)⟩, ⟨369, true, (59457/500000)⟩, ⟨358, true, (19839/200000)⟩, ⟨139, true, (128849/1000000)⟩, ⟨38, true, (100441/1000000)⟩, ⟨36, true, (163553/1000000)⟩, ⟨468, true, (324053/1000000)⟩, ⟨359, true, (178187/500000)⟩, ⟨279, true, (354537/1000000)⟩, ⟨259, true, (175657/500000)⟩, ⟨49, true, (73381/200000)⟩, ⟨58, true, (702707/1000000)⟩, ⟨35, true, (714131/1000000)⟩, ⟨237, true, (39119/250000)⟩, ⟨37, true, (10207/50000)⟩, ⟨27, true, (3897/31250)⟩, ⟨16, true, (12877/100000)⟩, ⟨567, true, (38629/250000)⟩, ⟨57, true, (365487/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 27, 29, 33, 37, 38, 39, 40, 43, 45, 49, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [27, 68, 7], ⟨234, true, (356549/1000000)⟩⟩, ⟨.polynomial 30, [28, 15, 60], ⟨235, true, (84211/200000)⟩⟩, ⟨.polynomial 33, [9, 58, 11], ⟨349, true, (178367/500000)⟩⟩, ⟨.polynomial 34, [62, 7, 34], ⟨356, true, (70527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 0, 77, 23, 76, 21, 55], ⟨169, true, (96803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [53, 64, 37, 33, 30, 21], ⟨578, true, (115923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 65, 38, 34, 78, 23, 57], ⟨179, true, (26987/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [54, 65, 37, 26, 31, 4, 59], ⟨469, true, (183053/1000000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (183053/1000000)⟩, ⟨179, true, (26987/250000)⟩, ⟨578, true, (115923/1000000)⟩, ⟨169, true, (96803/1000000)⟩, ⟨356, true, (70527/200000)⟩, ⟨349, true, (178367/500000)⟩, ⟨235, true, (84211/200000)⟩, ⟨234, true, (356549/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [54, 16, 81, 82, 10, 34], ⟨36, true, (163779/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [55, 17, 82, 83, 87, 8, 7], ⟨236, true, (17619/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [53, 2, 81, 84, 39, 78, 32], ⟨267, true, (64729/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [51, 18, 79, 38, 88, 37, 11], ⟨57, true, (91671/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [52, 19, 80, 39, 87, 3, 86], ⟨67, true, (102973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [53, 20, 81, 40, 80, 9, 21], ⟨567, true, (77977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [54, 21, 82, 41, 37, 35, 67], ⟨579, true, (172019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [53, 73, 81, 5, 38, 36, 66], ⟨569, true, (166511/1000000)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (166511/1000000)⟩, ⟨579, true, (172019/1000000)⟩, ⟨567, true, (77977/500000)⟩, ⟨67, true, (102973/1000000)⟩, ⟨57, true, (91671/250000)⟩, ⟨267, true, (64729/500000)⟩, ⟨236, true, (17619/100000)⟩, ⟨36, true, (163779/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [54, 74, 82, 6, 38, 72, 9], ⟨679, true, (33461/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [54, 32, 81, 7, 93, 18, 89], ⟨16, true, (8069/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [54, 30, 84, 85, 86, 73, 28], ⟨467, true, (103207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 28, 75, 26, 77, 32, 14], ⟨167, true, (100881/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [54, 6, 24, 79, 98, 97, 95], ⟨27, true, (24983/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [55, 7, 25, 80, 82, 75, 41], ⟨478, true, (5123/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [55, 72, 16, 8, 48, 13, 40], ⟨37, true, (25607/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [56, 73, 17, 9, 21, 13, 93], ⟨237, true, (79043/500000)⟩⟩]
def state30 : List Endpoint := [⟨237, true, (79043/500000)⟩, ⟨37, true, (25607/125000)⟩, ⟨478, true, (5123/40000)⟩, ⟨27, true, (24983/200000)⟩, ⟨167, true, (100881/1000000)⟩, ⟨467, true, (103207/1000000)⟩, ⟨16, true, (8069/62500)⟩, ⟨679, true, (33461/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [11, 28], ⟨35, true, (357471/500000)⟩⟩, ⟨.polynomial 37, [12, 75], ⟨58, true, (702823/1000000)⟩⟩, ⟨.polynomial 38, [3, 31, 33], ⟨34, true, (451289/1000000)⟩⟩, ⟨.polynomial 39, [18, 9, 85], ⟨13, true, (385883/1000000)⟩⟩, ⟨.polynomial 40, [33, 39, 6], ⟨48, true, (416359/1000000)⟩⟩, ⟨.polynomial 41, [103, 100, 21], ⟨49, true, (369053/1000000)⟩⟩, ⟨.polynomial 42, [6, 44, 89], ⟨235, true, (84533/200000)⟩⟩, ⟨.polynomial 43, [37, 95, 23], ⟨249, true, (222919/500000)⟩⟩]
def state31 : List Endpoint := [⟨249, true, (222919/500000)⟩, ⟨235, true, (84533/200000)⟩, ⟨49, true, (369053/1000000)⟩, ⟨48, true, (416359/1000000)⟩, ⟨13, true, (385883/1000000)⟩, ⟨34, true, (451289/1000000)⟩, ⟨58, true, (702823/1000000)⟩, ⟨35, true, (357471/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨249, true, (222919/500000)⟩, ⟨235, true, (84533/200000)⟩, ⟨49, true, (369053/1000000)⟩, ⟨48, true, (416359/1000000)⟩, ⟨13, true, (385883/1000000)⟩, ⟨34, true, (451289/1000000)⟩, ⟨58, true, (702823/1000000)⟩, ⟨35, true, (357471/500000)⟩, ⟨237, true, (79043/500000)⟩, ⟨37, true, (25607/125000)⟩, ⟨478, true, (5123/40000)⟩, ⟨27, true, (24983/200000)⟩, ⟨167, true, (100881/1000000)⟩, ⟨467, true, (103207/1000000)⟩, ⟨16, true, (8069/62500)⟩, ⟨679, true, (33461/250000)⟩, ⟨569, true, (166511/1000000)⟩, ⟨579, true, (172019/1000000)⟩, ⟨567, true, (77977/500000)⟩, ⟨67, true, (102973/1000000)⟩, ⟨57, true, (91671/250000)⟩, ⟨267, true, (64729/500000)⟩, ⟨578, true, (115923/1000000)⟩, ⟨169, true, (96803/1000000)⟩, ⟨45, true, (195111/500000)⟩, ⟨278, true, (56467/500000)⟩, ⟨367, true, (105119/1000000)⟩, ⟨347, true, (107073/1000000)⟩, ⟨257, true, (171579/1000000)⟩, ⟨358, true, (19839/200000)⟩, ⟨38, true, (100441/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 32, 35, 36, 39, 46, 48, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 44, [28, 25, 22], ⟨258, true, (100109/250000)⟩⟩, ⟨.polynomial 45, [65, 62, 17], ⟨259, true, (352511/1000000)⟩⟩, ⟨.polynomial 46, [65, 23, 14], ⟨127, true, (323339/1000000)⟩⟩, ⟨.polynomial 47, [24, 64, 18], ⟨279, true, (178151/500000)⟩⟩, ⟨.polynomial 57, [31, 30, 17], ⟨346, true, (315399/1000000)⟩⟩, ⟨.polynomial 48, [61, 31, 23], ⟨356, true, (354073/1000000)⟩⟩, ⟨.polynomial 49, [62, 59, 23], ⟨359, true, (358019/1000000)⟩⟩, ⟨.polynomial 50, [20, 17, 55], ⟨468, true, (162141/500000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (162141/500000)⟩, ⟨359, true, (358019/1000000)⟩, ⟨356, true, (354073/1000000)⟩, ⟨346, true, (315399/1000000)⟩, ⟨279, true, (178151/500000)⟩, ⟨127, true, (323339/1000000)⟩, ⟨259, true, (352511/1000000)⟩, ⟨258, true, (100109/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 2, [83, 14, 82, 38, 54], ⟨28, true, (6659/62500)⟩⟩, ⟨.polynomial 3, [14, 79, 16, 80, 53], ⟨36, true, (81997/500000)⟩⟩, ⟨.polynomial 4, [81, 16, 13, 80, 54], ⟨68, true, (78689/500000)⟩⟩, ⟨.polynomial 5, [86, 40, 18, 78, 48], ⟨38, true, (12569/125000)⟩⟩, ⟨.polynomial 59, [36, 68, 32, 72, 58], ⟨457, true, (93073/1000000)⟩⟩, ⟨.polynomial 51, [33, 42, 19, 69, 59], ⟨578, true, (116071/1000000)⟩⟩, ⟨.polynomial 6, [18, 63, 83, 71, 54], ⟨139, true, (129011/1000000)⟩⟩, ⟨.polynomial 8, [3, 67, 21, 73, 57], ⟨358, true, (99223/1000000)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (99223/1000000)⟩, ⟨139, true, (129011/1000000)⟩, ⟨578, true, (116071/1000000)⟩, ⟨457, true, (93073/1000000)⟩, ⟨38, true, (12569/125000)⟩, ⟨68, true, (78689/500000)⟩, ⟨36, true, (81997/500000)⟩, ⟨28, true, (6659/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 52, [71, 18, 39, 21, 1, 87, 59], ⟨369, true, (119531/1000000)⟩⟩, ⟨.polynomial 53, [77, 28, 41, 25, 24, 82, 64], ⟨257, true, (86253/500000)⟩⟩, ⟨.polynomial 58, [77, 79, 73, 18, 13, 80, 53], ⟨146, true, (159437/1000000)⟩⟩, ⟨.polynomial 12, [76, 80, 74, 17, 13, 81, 54], ⟨156, true, (152687/1000000)⟩⟩, ⟨.polynomial 13, [39, 4, 68, 27, 9, 76, 52], ⟨78, true, (149101/1000000)⟩⟩, ⟨.polynomial 14, [87, 77, 18, 81, 86, 78, 58], ⟨147, true, (183871/1000000)⟩⟩, ⟨.polynomial 15, [87, 15, 18, 82, 22, 78, 59], ⟨479, true, (157723/1000000)⟩⟩, ⟨.polynomial 17, [47, 78, 93, 82, 94, 80, 68], ⟨456, true, (204259/1000000)⟩⟩]
def state34 : List Endpoint := [⟨456, true, (204259/1000000)⟩, ⟨479, true, (157723/1000000)⟩, ⟨147, true, (183871/1000000)⟩, ⟨78, true, (149101/1000000)⟩, ⟨156, true, (152687/1000000)⟩, ⟨146, true, (159437/1000000)⟩, ⟨257, true, (86253/500000)⟩, ⟨369, true, (119531/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [48, 78, 76, 33, 27, 80, 63], ⟨347, true, (53659/500000)⟩⟩, ⟨.polynomial 21, [99, 17, 24, 96, 16, 1, 64], ⟨246, true, (8527/50000)⟩⟩, ⟨.polynomial 22, [101, 13, 33, 91, 100, 1, 63], ⟨47, true, (3489/25000)⟩⟩, ⟨.polynomial 23, [34, 75, 11, 46, 15, 45, 66], ⟨367, true, (52703/500000)⟩⟩, ⟨.polynomial 55, [103, 14, 29, 7, 102, 82, 74], ⟨278, true, (56909/500000)⟩⟩, ⟨.polynomial 25, [38, 2, 4], ⟨34, true, (225867/500000)⟩⟩, ⟨.polynomial 26, [20, 44, 85], ⟨13, true, (193049/500000)⟩⟩, ⟨.polynomial 27, [102, 101, 7], ⟨45, true, (390259/1000000)⟩⟩]
def state35 : List Endpoint := [⟨45, true, (390259/1000000)⟩, ⟨13, true, (193049/500000)⟩, ⟨34, true, (225867/500000)⟩, ⟨278, true, (56909/500000)⟩, ⟨367, true, (52703/500000)⟩, ⟨47, true, (3489/25000)⟩, ⟨246, true, (8527/50000)⟩, ⟨347, true, (53659/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 56, [40, 97, 7], ⟨234, true, (89601/250000)⟩⟩, ⟨.polynomial 30, [41, 15, 89], ⟨235, true, (52949/125000)⟩⟩, ⟨.polynomial 33, [9, 87, 11], ⟨349, true, (358041/1000000)⟩⟩, ⟨.polynomial 34, [91, 7, 53], ⟨356, true, (8859/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 0, 106, 26, 105, 21, 85], ⟨169, true, (4841/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [83, 93, 57, 46, 5, 97], ⟨457, true, (93077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [84, 94, 58, 47, 44, 22], ⟨578, true, (58041/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 95, 59, 48, 108, 24, 88], ⟨179, true, (21613/200000)⟩⟩]
def state36 : List Endpoint := [⟨179, true, (21613/200000)⟩, ⟨578, true, (58041/500000)⟩, ⟨457, true, (93077/1000000)⟩, ⟨169, true, (4841/50000)⟩, ⟨356, true, (8859/25000)⟩, ⟨349, true, (358041/1000000)⟩, ⟨235, true, (52949/125000)⟩, ⟨234, true, (89601/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨179, true, (21613/200000)⟩, ⟨578, true, (58041/500000)⟩, ⟨457, true, (93077/1000000)⟩, ⟨169, true, (4841/50000)⟩, ⟨356, true, (8859/25000)⟩, ⟨349, true, (358041/1000000)⟩, ⟨235, true, (52949/125000)⟩, ⟨234, true, (89601/250000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨13, true, (193049/500000)⟩, ⟨34, true, (225867/500000)⟩, ⟨278, true, (56909/500000)⟩, ⟨367, true, (52703/500000)⟩, ⟨47, true, (3489/25000)⟩, ⟨246, true, (8527/50000)⟩, ⟨347, true, (53659/500000)⟩, ⟨456, true, (204259/1000000)⟩, ⟨479, true, (157723/1000000)⟩, ⟨147, true, (183871/1000000)⟩, ⟨78, true, (149101/1000000)⟩, ⟨156, true, (152687/1000000)⟩, ⟨146, true, (159437/1000000)⟩, ⟨257, true, (86253/500000)⟩, ⟨369, true, (119531/1000000)⟩, ⟨358, true, (99223/1000000)⟩, ⟨38, true, (12569/125000)⟩, ⟨36, true, (81997/500000)⟩, ⟨468, true, (162141/500000)⟩, ⟨359, true, (358019/1000000)⟩, ⟨279, true, (178151/500000)⟩, ⟨259, true, (352511/1000000)⟩, ⟨49, true, (369053/1000000)⟩, ⟨35, true, (357471/500000)⟩, ⟨237, true, (79043/500000)⟩, ⟨27, true, (24983/200000)⟩, ⟨16, true, (8069/62500)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 30, 32, 33, 36, 38, 42, 47, 48, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [50, 60, 35, 26, 31, 5, 55], ⟨469, true, (36749/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [50, 17, 76, 77, 11, 33], ⟨36, true, (164057/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [51, 18, 77, 78, 82, 9, 8], ⟨236, true, (22101/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [49, 2, 76, 79, 37, 73, 32], ⟨267, true, (12973/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [47, 19, 74, 37, 83, 36, 12], ⟨57, true, (183539/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [48, 20, 75, 38, 82, 3, 81], ⟨67, true, (25753/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 21, 76, 39, 75, 10, 22], ⟨567, true, (78239/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [50, 22, 77, 40, 37, 35, 63], ⟨579, true, (86271/500000)⟩⟩]
def state37 : List Endpoint := [⟨579, true, (86271/500000)⟩, ⟨567, true, (78239/500000)⟩, ⟨67, true, (25753/250000)⟩, ⟨57, true, (183539/500000)⟩, ⟨267, true, (12973/100000)⟩, ⟨236, true, (22101/125000)⟩, ⟨36, true, (164057/1000000)⟩, ⟨469, true, (36749/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [49, 68, 76, 5, 38, 36, 62], ⟨569, true, (2608/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 69, 77, 6, 38, 67, 9], ⟨679, true, (67069/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 33, 76, 7, 88, 19, 84], ⟨16, true, (129199/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [50, 31, 79, 80, 81, 13, 29], ⟨467, true, (20647/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 29, 70, 27, 72, 33, 15], ⟨167, true, (100973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [50, 6, 25, 74, 93, 92, 90], ⟨27, true, (62501/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [51, 7, 26, 75, 77, 71, 41], ⟨478, true, (12811/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [51, 68, 16, 8, 47, 13, 40], ⟨37, true, (205121/1000000)⟩⟩]
def state38 : List Endpoint := [⟨37, true, (205121/1000000)⟩, ⟨478, true, (12811/100000)⟩, ⟨27, true, (62501/500000)⟩, ⟨167, true, (100973/1000000)⟩, ⟨467, true, (20647/200000)⟩, ⟨16, true, (129199/1000000)⟩, ⟨679, true, (67069/500000)⟩, ⟨569, true, (2608/15625)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [52, 69, 17, 9, 22, 13, 88], ⟨237, true, (79303/500000)⟩⟩, ⟨.polynomial 36, [11, 29], ⟨35, true, (178817/250000)⟩⟩, ⟨.polynomial 37, [12, 71], ⟨58, true, (351431/500000)⟩⟩, ⟨.polynomial 38, [3, 32, 34], ⟨34, true, (451999/1000000)⟩⟩, ⟨.polynomial 39, [18, 9, 80], ⟨13, true, (24141/62500)⟩⟩, ⟨.polynomial 40, [34, 40, 6], ⟨48, true, (416771/1000000)⟩⟩, ⟨.polynomial 41, [98, 95, 21], ⟨49, true, (73949/200000)⟩⟩, ⟨.polynomial 42, [6, 45, 84], ⟨235, true, (26507/62500)⟩⟩]
def state39 : List Endpoint := [⟨235, true, (26507/62500)⟩, ⟨49, true, (73949/200000)⟩, ⟨48, true, (416771/1000000)⟩, ⟨13, true, (24141/62500)⟩, ⟨34, true, (451999/1000000)⟩, ⟨58, true, (351431/500000)⟩, ⟨35, true, (178817/250000)⟩, ⟨237, true, (79303/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 43, [38, 90, 23], ⟨249, true, (89457/200000)⟩⟩, ⟨.polynomial 44, [47, 36, 26], ⟨258, true, (201203/500000)⟩⟩, ⟨.polynomial 45, [95, 92, 17], ⟨259, true, (22057/62500)⟩⟩, ⟨.polynomial 46, [95, 23, 14], ⟨127, true, (323703/1000000)⟩⟩, ⟨.polynomial 47, [24, 94, 18], ⟨279, true, (89217/250000)⟩⟩, ⟨.polynomial 57, [44, 41, 17], ⟨346, true, (315959/1000000)⟩⟩, ⟨.polynomial 48, [91, 42, 23], ⟨356, true, (88721/250000)⟩⟩, ⟨.polynomial 49, [92, 89, 23], ⟨359, true, (179271/500000)⟩⟩]
def state40 : List Endpoint := [⟨359, true, (179271/500000)⟩, ⟨356, true, (88721/250000)⟩, ⟨346, true, (315959/1000000)⟩, ⟨279, true, (89217/250000)⟩, ⟨127, true, (323703/1000000)⟩, ⟨259, true, (22057/62500)⟩, ⟨258, true, (201203/500000)⟩, ⟨249, true, (89457/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨359, true, (179271/500000)⟩, ⟨356, true, (88721/250000)⟩, ⟨346, true, (315959/1000000)⟩, ⟨279, true, (89217/250000)⟩, ⟨127, true, (323703/1000000)⟩, ⟨259, true, (22057/62500)⟩, ⟨258, true, (201203/500000)⟩, ⟨249, true, (89457/200000)⟩, ⟨235, true, (26507/62500)⟩, ⟨49, true, (73949/200000)⟩, ⟨48, true, (416771/1000000)⟩, ⟨13, true, (24141/62500)⟩, ⟨34, true, (451999/1000000)⟩, ⟨58, true, (351431/500000)⟩, ⟨35, true, (178817/250000)⟩, ⟨237, true, (79303/500000)⟩, ⟨37, true, (205121/1000000)⟩, ⟨478, true, (12811/100000)⟩, ⟨27, true, (62501/500000)⟩, ⟨467, true, (20647/200000)⟩, ⟨16, true, (129199/1000000)⟩, ⟨567, true, (78239/500000)⟩, ⟨67, true, (25753/250000)⟩, ⟨57, true, (183539/500000)⟩, ⟨169, true, (4841/50000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨358, true, (99223/1000000)⟩, ⟨38, true, (12569/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 25, 26, 27, 35, 40, 56, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 50, [19, 17, 45], ⟨468, true, (64869/200000)⟩⟩, ⟨.polynomial 2, [73, 14, 72, 28, 44], ⟨28, true, (106583/1000000)⟩⟩, ⟨.polynomial 3, [14, 69, 16, 70, 43], ⟨36, true, (8207/50000)⟩⟩, ⟨.polynomial 4, [71, 16, 13, 70, 44], ⟨68, true, (157441/1000000)⟩⟩, ⟨.polynomial 5, [76, 30, 18, 68, 38], ⟨38, true, (25149/250000)⟩⟩, ⟨.polynomial 59, [30, 58, 28, 62, 48], ⟨457, true, (23283/250000)⟩⟩, ⟨.polynomial 51, [29, 32, 19, 59, 49], ⟨578, true, (116131/1000000)⟩⟩, ⟨.polynomial 6, [18, 53, 73, 61, 44], ⟨139, true, (16133/125000)⟩⟩]
def state41 : List Endpoint := [⟨139, true, (16133/125000)⟩, ⟨578, true, (116131/1000000)⟩, ⟨457, true, (23283/250000)⟩, ⟨38, true, (25149/250000)⟩, ⟨68, true, (157441/1000000)⟩, ⟨36, true, (8207/50000)⟩, ⟨28, true, (106583/1000000)⟩, ⟨468, true, (64869/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 8, [3, 57, 21, 63, 47], ⟨358, true, (99233/1000000)⟩⟩, ⟨.polynomial 52, [61, 18, 33, 21, 1, 77, 49], ⟨369, true, (4789/40000)⟩⟩, ⟨.polynomial 53, [67, 28, 35, 25, 24, 72, 54], ⟨257, true, (86403/500000)⟩⟩, ⟨.polynomial 58, [67, 69, 63, 18, 13, 70, 43], ⟨146, true, (31937/200000)⟩⟩, ⟨.polynomial 12, [66, 70, 64, 17, 13, 71, 44], ⟨156, true, (38209/250000)⟩⟩, ⟨.polynomial 13, [35, 4, 58, 27, 9, 66, 42], ⟨78, true, (9323/62500)⟩⟩, ⟨.polynomial 14, [77, 67, 18, 71, 76, 68, 48], ⟨147, true, (183931/1000000)⟩⟩, ⟨.polynomial 15, [77, 15, 18, 72, 22, 68, 49], ⟨479, true, (158059/1000000)⟩⟩]
def state42 : List Endpoint := [⟨479, true, (158059/1000000)⟩, ⟨147, true, (183931/1000000)⟩, ⟨78, true, (9323/62500)⟩, ⟨156, true, (38209/250000)⟩, ⟨146, true, (31937/200000)⟩, ⟨257, true, (86403/500000)⟩, ⟨369, true, (4789/40000)⟩, ⟨358, true, (99233/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 17, [41, 68, 83, 72, 84, 70, 58], ⟨456, true, (40853/200000)⟩⟩, ⟨.polynomial 54, [42, 68, 66, 33, 27, 70, 53], ⟨347, true, (107393/1000000)⟩⟩, ⟨.polynomial 21, [89, 17, 24, 86, 16, 1, 54], ⟨246, true, (170779/1000000)⟩⟩, ⟨.polynomial 22, [91, 13, 33, 81, 90, 1, 53], ⟨47, true, (27927/200000)⟩⟩, ⟨.polynomial 23, [34, 65, 11, 42, 15, 41, 56], ⟨367, true, (52757/500000)⟩⟩, ⟨.polynomial 55, [93, 14, 29, 7, 92, 72, 64], ⟨278, true, (114103/1000000)⟩⟩, ⟨.polynomial 25, [38, 2, 4], ⟨34, true, (452149/1000000)⟩⟩, ⟨.polynomial 26, [20, 43, 75], ⟨13, true, (386339/1000000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (386339/1000000)⟩, ⟨34, true, (452149/1000000)⟩, ⟨278, true, (114103/1000000)⟩, ⟨367, true, (52757/500000)⟩, ⟨47, true, (27927/200000)⟩, ⟨246, true, (170779/1000000)⟩, ⟨347, true, (107393/1000000)⟩, ⟨456, true, (40853/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 27, [92, 91, 7], ⟨45, true, (78053/200000)⟩⟩, ⟨.polynomial 56, [40, 87, 7], ⟨234, true, (358999/1000000)⟩⟩, ⟨.polynomial 30, [41, 15, 79], ⟨235, true, (106103/250000)⟩⟩, ⟨.polynomial 33, [9, 77, 11], ⟨349, true, (89613/250000)⟩⟩, ⟨.polynomial 34, [81, 7, 49], ⟨356, true, (22187/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 0, 96, 26, 95, 21, 75], ⟨169, true, (48413/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [73, 83, 53, 46, 5, 87], ⟨457, true, (93133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [74, 84, 54, 47, 44, 22], ⟨578, true, (23227/200000)⟩⟩]
def state44 : List Endpoint := [⟨578, true, (23227/200000)⟩, ⟨457, true, (93133/1000000)⟩, ⟨169, true, (48413/500000)⟩, ⟨356, true, (22187/62500)⟩, ⟨349, true, (89613/250000)⟩, ⟨235, true, (106103/250000)⟩, ⟨234, true, (358999/1000000)⟩, ⟨45, true, (78053/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 85, 55, 48, 98, 24, 78], ⟨179, true, (108103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [75, 85, 53, 30, 42, 5, 80], ⟨469, true, (183961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [75, 17, 101, 102, 11, 48], ⟨36, true, (164161/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [76, 18, 102, 103, 107, 9, 8], ⟨236, true, (177007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [74, 2, 101, 104, 54, 98, 39], ⟨267, true, (129821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [72, 19, 99, 52, 108, 51, 12], ⟨57, true, (367213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [73, 20, 100, 53, 107, 3, 106], ⟨67, true, (103027/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [74, 21, 101, 54, 100, 10, 22], ⟨567, true, (9791/62500)⟩⟩]
def state45 : List Endpoint := [⟨567, true, (9791/62500)⟩, ⟨67, true, (103027/1000000)⟩, ⟨57, true, (367213/1000000)⟩, ⟨267, true, (129821/1000000)⟩, ⟨236, true, (177007/1000000)⟩, ⟨36, true, (164161/1000000)⟩, ⟨469, true, (183961/1000000)⟩, ⟨179, true, (108103/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨567, true, (9791/62500)⟩, ⟨67, true, (103027/1000000)⟩, ⟨57, true, (367213/1000000)⟩, ⟨267, true, (129821/1000000)⟩, ⟨236, true, (177007/1000000)⟩, ⟨36, true, (164161/1000000)⟩, ⟨469, true, (183961/1000000)⟩, ⟨179, true, (108103/1000000)⟩, ⟨578, true, (23227/200000)⟩, ⟨457, true, (93133/1000000)⟩, ⟨169, true, (48413/500000)⟩, ⟨235, true, (106103/250000)⟩, ⟨45, true, (78053/200000)⟩, ⟨13, true, (386339/1000000)⟩, ⟨278, true, (114103/1000000)⟩, ⟨367, true, (52757/500000)⟩, ⟨47, true, (27927/200000)⟩, ⟨246, true, (170779/1000000)⟩, ⟨347, true, (107393/1000000)⟩, ⟨479, true, (158059/1000000)⟩, ⟨147, true, (183931/1000000)⟩, ⟨78, true, (9323/62500)⟩, ⟨156, true, (38209/250000)⟩, ⟨146, true, (31937/200000)⟩, ⟨257, true, (86403/500000)⟩, ⟨369, true, (4789/40000)⟩, ⟨358, true, (99233/1000000)⟩, ⟨38, true, (25149/250000)⟩, ⟨468, true, (64869/200000)⟩, ⟨359, true, (179271/500000)⟩, ⟨279, true, (89217/250000)⟩, ⟨259, true, (22057/62500)⟩, ⟨35, true, (178817/250000)⟩, ⟨237, true, (79303/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 35, 39, 40, 43, 45, 54, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [41, 18, 68, 33, 31, 29, 54], ⟨579, true, (17271/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [40, 59, 67, 5, 32, 30, 53], ⟨569, true, (83521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [41, 60, 68, 6, 32, 58, 9], ⟨679, true, (16779/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 28, 67, 7, 79, 16, 75], ⟨16, true, (129229/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [41, 26, 70, 71, 72, 13, 24], ⟨467, true, (6453/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 24, 61, 23, 63, 28, 15], ⟨167, true, (50501/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [41, 6, 21, 65, 84, 83, 81], ⟨27, true, (25007/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [42, 7, 22, 66, 68, 62, 35], ⟨478, true, (128119/1000000)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (128119/1000000)⟩, ⟨27, true, (25007/200000)⟩, ⟨167, true, (50501/500000)⟩, ⟨467, true, (6453/62500)⟩, ⟨16, true, (129229/1000000)⟩, ⟨679, true, (16779/125000)⟩, ⟨569, true, (83521/500000)⟩, ⟨579, true, (17271/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [42, 59, 16, 8, 40, 13, 35], ⟨37, true, (25653/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [43, 60, 17, 9, 20, 13, 79], ⟨237, true, (6351/40000)⟩⟩, ⟨.polynomial 36, [11, 25], ⟨35, true, (715391/1000000)⟩⟩, ⟨.polynomial 37, [12, 62], ⟨58, true, (702877/1000000)⟩⟩, ⟨.polynomial 38, [3, 28, 30], ⟨34, true, (113063/250000)⟩⟩, ⟨.polynomial 39, [18, 9, 71], ⟨13, true, (38639/100000)⟩⟩, ⟨.polynomial 40, [30, 35, 6], ⟨48, true, (208461/500000)⟩⟩, ⟨.polynomial 41, [89, 86, 21], ⟨49, true, (369961/1000000)⟩⟩]
def state47 : List Endpoint := [⟨49, true, (369961/1000000)⟩, ⟨48, true, (208461/500000)⟩, ⟨13, true, (38639/100000)⟩, ⟨34, true, (113063/250000)⟩, ⟨58, true, (702877/1000000)⟩, ⟨35, true, (715391/1000000)⟩, ⟨237, true, (6351/40000)⟩, ⟨37, true, (25653/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 42, [6, 40, 75], ⟨235, true, (424581/1000000)⟩⟩, ⟨.polynomial 43, [34, 81, 23], ⟨249, true, (22387/50000)⟩⟩, ⟨.polynomial 44, [42, 32, 26], ⟨258, true, (100761/250000)⟩⟩, ⟨.polynomial 45, [86, 83, 17], ⟨259, true, (176521/500000)⟩⟩, ⟨.polynomial 46, [86, 23, 14], ⟨127, true, (323823/1000000)⟩⟩, ⟨.polynomial 47, [24, 85, 18], ⟨279, true, (357053/1000000)⟩⟩, ⟨.polynomial 57, [40, 37, 17], ⟨346, true, (63231/200000)⟩⟩, ⟨.polynomial 48, [82, 38, 23], ⟨356, true, (35517/100000)⟩⟩]
def state48 : List Endpoint := [⟨356, true, (35517/100000)⟩, ⟨346, true, (63231/200000)⟩, ⟨279, true, (357053/1000000)⟩, ⟨127, true, (323823/1000000)⟩, ⟨259, true, (176521/500000)⟩, ⟨258, true, (100761/250000)⟩, ⟨249, true, (22387/50000)⟩, ⟨235, true, (424581/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 49, [83, 80, 23], ⟨359, true, (35871/100000)⟩⟩, ⟨.polynomial 50, [20, 17, 76], ⟨468, true, (324367/1000000)⟩⟩, ⟨.polynomial 2, [104, 14, 103, 53, 75], ⟨28, true, (106599/1000000)⟩⟩, ⟨.polynomial 3, [14, 100, 16, 101, 74], ⟨36, true, (164193/1000000)⟩⟩, ⟨.polynomial 4, [102, 16, 13, 101, 75], ⟨68, true, (31493/200000)⟩⟩, ⟨.polynomial 5, [107, 55, 18, 99, 69], ⟨38, true, (25153/250000)⟩⟩, ⟨.polynomial 59, [42, 89, 32, 93, 79], ⟨457, true, (2911/31250)⟩⟩, ⟨.polynomial 51, [33, 57, 19, 90, 80], ⟨578, true, (14519/125000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (14519/125000)⟩, ⟨457, true, (2911/31250)⟩, ⟨38, true, (25153/250000)⟩, ⟨68, true, (31493/200000)⟩, ⟨36, true, (164193/1000000)⟩, ⟨28, true, (106599/1000000)⟩, ⟨468, true, (324367/1000000)⟩, ⟨359, true, (35871/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨578, true, (14519/125000)⟩, ⟨457, true, (2911/31250)⟩, ⟨38, true, (25153/250000)⟩, ⟨68, true, (31493/200000)⟩, ⟨36, true, (164193/1000000)⟩, ⟨28, true, (106599/1000000)⟩, ⟨468, true, (324367/1000000)⟩, ⟨359, true, (35871/100000)⟩, ⟨356, true, (35517/100000)⟩, ⟨346, true, (63231/200000)⟩, ⟨279, true, (357053/1000000)⟩, ⟨127, true, (323823/1000000)⟩, ⟨259, true, (176521/500000)⟩, ⟨258, true, (100761/250000)⟩, ⟨249, true, (22387/50000)⟩, ⟨235, true, (424581/1000000)⟩, ⟨49, true, (369961/1000000)⟩, ⟨48, true, (208461/500000)⟩, ⟨13, true, (38639/100000)⟩, ⟨34, true, (113063/250000)⟩, ⟨58, true, (702877/1000000)⟩, ⟨35, true, (715391/1000000)⟩, ⟨237, true, (6351/40000)⟩, ⟨37, true, (25653/125000)⟩, ⟨27, true, (25007/200000)⟩, ⟨16, true, (129229/1000000)⟩, ⟨567, true, (9791/62500)⟩, ⟨67, true, (103027/1000000)⟩, ⟨57, true, (367213/1000000)⟩, ⟨169, true, (48413/500000)⟩, ⟨45, true, (78053/200000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 32, 33, 34, 42, 44, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 6, [18, 49, 69, 57, 40], ⟨139, true, (129083/1000000)⟩⟩, ⟨.polynomial 8, [3, 53, 21, 59, 43], ⟨358, true, (99237/1000000)⟩⟩, ⟨.polynomial 52, [57, 18, 31, 21, 1, 73, 45], ⟨369, true, (11979/100000)⟩⟩, ⟨.polynomial 53, [63, 27, 33, 25, 24, 68, 50], ⟨257, true, (34581/200000)⟩⟩, ⟨.polynomial 58, [63, 65, 59, 18, 13, 66, 39], ⟨146, true, (31953/200000)⟩⟩, ⟨.polynomial 12, [62, 66, 60, 17, 13, 67, 40], ⟨156, true, (19111/125000)⟩⟩, ⟨.polynomial 13, [33, 4, 54, 27, 9, 62, 38], ⟨78, true, (74597/500000)⟩⟩, ⟨.polynomial 14, [73, 63, 18, 67, 72, 64, 44], ⟨147, true, (3679/20000)⟩⟩]
def state50 : List Endpoint := [⟨147, true, (3679/20000)⟩, ⟨78, true, (74597/500000)⟩, ⟨156, true, (19111/125000)⟩, ⟨146, true, (31953/200000)⟩, ⟨257, true, (34581/200000)⟩, ⟨369, true, (11979/100000)⟩, ⟨358, true, (99237/1000000)⟩, ⟨139, true, (129083/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 15, [73, 15, 18, 68, 22, 64, 45], ⟨479, true, (158167/1000000)⟩⟩, ⟨.polynomial 17, [39, 64, 79, 68, 80, 66, 54], ⟨456, true, (102133/500000)⟩⟩, ⟨.polynomial 54, [40, 64, 62, 33, 27, 66, 49], ⟨347, true, (107421/1000000)⟩⟩, ⟨.polynomial 21, [85, 17, 24, 82, 16, 1, 50], ⟨246, true, (85429/500000)⟩⟩, ⟨.polynomial 22, [87, 13, 33, 77, 86, 1, 49], ⟨47, true, (139663/1000000)⟩⟩, ⟨.polynomial 23, [34, 61, 11, 40, 15, 39, 52], ⟨367, true, (105553/1000000)⟩⟩, ⟨.polynomial 55, [89, 14, 29, 7, 88, 68, 60], ⟨278, true, (57099/500000)⟩⟩, ⟨.polynomial 25, [38, 2, 4], ⟨34, true, (113077/250000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (113077/250000)⟩, ⟨278, true, (57099/500000)⟩, ⟨367, true, (105553/1000000)⟩, ⟨47, true, (139663/1000000)⟩, ⟨246, true, (85429/500000)⟩, ⟨347, true, (107421/1000000)⟩, ⟨456, true, (102133/500000)⟩, ⟨479, true, (158167/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 26, [20, 41, 71], ⟨13, true, (193211/500000)⟩⟩, ⟨.polynomial 27, [88, 87, 7], ⟨45, true, (195133/500000)⟩⟩, ⟨.polynomial 56, [40, 83, 7], ⟨234, true, (89799/250000)⟩⟩, ⟨.polynomial 30, [41, 15, 75], ⟨235, true, (10617/25000)⟩⟩, ⟨.polynomial 33, [9, 73, 11], ⟨349, true, (89647/250000)⟩⟩, ⟨.polynomial 34, [77, 7, 47], ⟨356, true, (355209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 0, 92, 26, 91, 21, 71], ⟨169, true, (24207/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [69, 79, 51, 46, 43, 21], ⟨578, true, (58077/500000)⟩⟩]
def state52 : List Endpoint := [⟨578, true, (58077/500000)⟩, ⟨169, true, (24207/250000)⟩, ⟨356, true, (355209/1000000)⟩, ⟨349, true, (89647/250000)⟩, ⟨235, true, (10617/25000)⟩, ⟨234, true, (89799/250000)⟩, ⟨45, true, (195133/500000)⟩, ⟨13, true, (193211/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 80, 52, 47, 93, 23, 73], ⟨179, true, (108117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [70, 80, 50, 29, 41, 4, 75], ⟨469, true, (18403/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [70, 16, 96, 97, 10, 47], ⟨36, true, (164201/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [71, 17, 97, 98, 102, 8, 7], ⟨236, true, (11067/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [69, 2, 96, 99, 52, 93, 38], ⟨267, true, (32463/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [67, 18, 94, 51, 103, 50, 11], ⟨57, true, (367259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [68, 19, 95, 52, 102, 3, 101], ⟨67, true, (103033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [69, 20, 96, 53, 95, 9, 21], ⟨567, true, (31343/200000)⟩⟩]
def state53 : List Endpoint := [⟨567, true, (31343/200000)⟩, ⟨67, true, (103033/1000000)⟩, ⟨57, true, (367259/1000000)⟩, ⟨267, true, (32463/250000)⟩, ⟨236, true, (11067/62500)⟩, ⟨36, true, (164201/1000000)⟩, ⟨469, true, (18403/100000)⟩, ⟨179, true, (108117/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [70, 21, 97, 54, 44, 39, 83], ⟨579, true, (86383/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [69, 88, 96, 5, 45, 40, 82], ⟨569, true, (41771/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 89, 97, 6, 44, 87, 9], ⟨679, true, (134263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [70, 32, 96, 7, 108, 18, 104], ⟨16, true, (129239/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [70, 30, 99, 100, 101, 37, 28], ⟨467, true, (103253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 28, 90, 26, 92, 32, 14], ⟨167, true, (101011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [70, 6, 24, 94, 113, 112, 110], ⟨27, true, (125047/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [71, 7, 25, 95, 97, 91, 45], ⟨478, true, (64061/500000)⟩⟩]
def state54 : List Endpoint := [⟨478, true, (64061/500000)⟩, ⟨27, true, (125047/1000000)⟩, ⟨167, true, (101011/1000000)⟩, ⟨467, true, (103253/1000000)⟩, ⟨16, true, (129239/1000000)⟩, ⟨679, true, (134263/1000000)⟩, ⟨569, true, (41771/250000)⟩, ⟨579, true, (86383/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨478, true, (64061/500000)⟩, ⟨27, true, (125047/1000000)⟩, ⟨167, true, (101011/1000000)⟩, ⟨467, true, (103253/1000000)⟩, ⟨16, true, (129239/1000000)⟩, ⟨679, true, (134263/1000000)⟩, ⟨569, true, (41771/250000)⟩, ⟨579, true, (86383/500000)⟩, ⟨567, true, (31343/200000)⟩, ⟨67, true, (103033/1000000)⟩, ⟨57, true, (367259/1000000)⟩, ⟨267, true, (32463/250000)⟩, ⟨236, true, (11067/62500)⟩, ⟨36, true, (164201/1000000)⟩, ⟨469, true, (18403/100000)⟩, ⟨578, true, (58077/500000)⟩, ⟨169, true, (24207/250000)⟩, ⟨235, true, (10617/25000)⟩, ⟨45, true, (195133/500000)⟩, ⟨278, true, (57099/500000)⟩, ⟨367, true, (105553/1000000)⟩, ⟨47, true, (139663/1000000)⟩, ⟨246, true, (85429/500000)⟩, ⟨347, true, (107421/1000000)⟩, ⟨456, true, (102133/500000)⟩, ⟨78, true, (74597/500000)⟩, ⟨257, true, (34581/200000)⟩, ⟨358, true, (99237/1000000)⟩, ⟨38, true, (25153/250000)⟩, ⟨35, true, (715391/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 25, 26, 27, 28, 29, 30, 33, 36, 38, 42, 61, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [30, 47, 15, 8, 29, 13, 28], ⟨37, true, (205263/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [31, 48, 16, 9, 18, 13, 67], ⟨237, true, (15883/100000)⟩⟩, ⟨.polynomial 36, [11, 22], ⟨35, true, (178859/250000)⟩⟩, ⟨.polynomial 37, [12, 50], ⟨58, true, (702883/1000000)⟩⟩, ⟨.polynomial 38, [3, 25, 27], ⟨34, true, (452347/1000000)⟩⟩, ⟨.polynomial 39, [18, 9, 59], ⟨13, true, (9661/25000)⟩⟩, ⟨.polynomial 40, [27, 31, 6], ⟨48, true, (416979/1000000)⟩⟩, ⟨.polynomial 41, [77, 74, 21], ⟨49, true, (37003/100000)⟩⟩]
def state55 : List Endpoint := [⟨49, true, (37003/100000)⟩, ⟨48, true, (416979/1000000)⟩, ⟨13, true, (9661/25000)⟩, ⟨34, true, (452347/1000000)⟩, ⟨58, true, (702883/1000000)⟩, ⟨35, true, (178859/250000)⟩, ⟨237, true, (15883/100000)⟩, ⟨37, true, (205263/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 43, [30, 68, 22], ⟨249, true, (27993/62500)⟩⟩, ⟨.polynomial 44, [35, 28, 24], ⟨258, true, (403257/1000000)⟩⟩, ⟨.polynomial 45, [73, 70, 16], ⟨259, true, (88271/250000)⟩⟩, ⟨.polynomial 46, [73, 22, 13], ⟨127, true, (323863/1000000)⟩⟩, ⟨.polynomial 47, [23, 72, 17], ⟨279, true, (71423/200000)⟩⟩, ⟨.polynomial 48, [68, 33, 21], ⟨356, true, (88817/250000)⟩⟩, ⟨.polynomial 49, [69, 66, 21], ⟨359, true, (179383/500000)⟩⟩, ⟨.polynomial 50, [18, 15, 62], ⟨468, true, (519/1600)⟩⟩]
def state56 : List Endpoint := [⟨468, true, (519/1600)⟩, ⟨359, true, (179383/500000)⟩, ⟨356, true, (88817/250000)⟩, ⟨279, true, (71423/200000)⟩, ⟨127, true, (323863/1000000)⟩, ⟨259, true, (88271/250000)⟩, ⟨258, true, (403257/1000000)⟩, ⟨249, true, (27993/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 2, [90, 12, 89, 44, 61], ⟨28, true, (21321/200000)⟩⟩, ⟨.polynomial 3, [12, 86, 14, 87, 60], ⟨36, true, (41053/250000)⟩⟩, ⟨.polynomial 4, [88, 14, 11, 87, 61], ⟨68, true, (78737/500000)⟩⟩, ⟨.polynomial 5, [93, 46, 16, 85, 55], ⟨38, true, (50309/500000)⟩⟩, ⟨.polynomial 59, [38, 75, 30, 79, 65], ⟨457, true, (93159/1000000)⟩⟩, ⟨.polynomial 51, [31, 48, 17, 76, 66], ⟨578, true, (363/3125)⟩⟩, ⟨.polynomial 6, [16, 70, 90, 78, 61], ⟨139, true, (12909/100000)⟩⟩, ⟨.polynomial 8, [3, 74, 19, 80, 64], ⟨358, true, (49619/500000)⟩⟩]
def state57 : List Endpoint := [⟨358, true, (49619/500000)⟩, ⟨139, true, (12909/100000)⟩, ⟨578, true, (363/3125)⟩, ⟨457, true, (93159/1000000)⟩, ⟨38, true, (50309/500000)⟩, ⟨68, true, (78737/500000)⟩, ⟨36, true, (41053/250000)⟩, ⟨28, true, (21321/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 52, [78, 16, 40, 19, 1, 94, 66], ⟨369, true, (119813/1000000)⟩⟩, ⟨.polynomial 53, [84, 26, 43, 23, 22, 89, 71], ⟨257, true, (86469/500000)⟩⟩, ⟨.polynomial 12, [82, 86, 80, 15, 12, 87, 60], ⟨156, true, (30581/200000)⟩⟩, ⟨.polynomial 13, [36, 3, 74, 24, 8, 82, 58], ⟨78, true, (149203/1000000)⟩⟩, ⟨.polynomial 14, [93, 83, 16, 87, 92, 84, 64], ⟨147, true, (183957/1000000)⟩⟩, ⟨.polynomial 15, [93, 14, 16, 88, 20, 84, 65], ⟨479, true, (79101/500000)⟩⟩, ⟨.polynomial 54, [48, 83, 81, 29, 23, 85, 68], ⟨347, true, (107431/1000000)⟩⟩, ⟨.polynomial 21, [104, 15, 21, 101, 14, 55, 69], ⟨246, true, (42721/250000)⟩⟩]
def state58 : List Endpoint := [⟨246, true, (42721/250000)⟩, ⟨347, true, (107431/1000000)⟩, ⟨479, true, (79101/500000)⟩, ⟨147, true, (183957/1000000)⟩, ⟨78, true, (149203/1000000)⟩, ⟨156, true, (30581/200000)⟩, ⟨257, true, (86469/500000)⟩, ⟨369, true, (119813/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨246, true, (42721/250000)⟩, ⟨347, true, (107431/1000000)⟩, ⟨479, true, (79101/500000)⟩, ⟨147, true, (183957/1000000)⟩, ⟨78, true, (149203/1000000)⟩, ⟨156, true, (30581/200000)⟩, ⟨257, true, (86469/500000)⟩, ⟨369, true, (119813/1000000)⟩, ⟨358, true, (49619/500000)⟩, ⟨139, true, (12909/100000)⟩, ⟨578, true, (363/3125)⟩, ⟨457, true, (93159/1000000)⟩, ⟨38, true, (50309/500000)⟩, ⟨36, true, (41053/250000)⟩, ⟨468, true, (519/1600)⟩, ⟨359, true, (179383/500000)⟩, ⟨279, true, (71423/200000)⟩, ⟨259, true, (88271/250000)⟩, ⟨49, true, (37003/100000)⟩, ⟨35, true, (178859/250000)⟩, ⟨237, true, (15883/100000)⟩, ⟨37, true, (205263/1000000)⟩, ⟨27, true, (125047/1000000)⟩, ⟨16, true, (129239/1000000)⟩, ⟨567, true, (31343/200000)⟩, ⟨67, true, (103033/1000000)⟩, ⟨57, true, (367259/1000000)⟩, ⟨45, true, (195133/500000)⟩, ⟨456, true, (102133/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 21, 24, 29, 30, 31, 33, 36, 40, 41, 42, 50, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 22, [72, 11, 19, 63, 71, 1, 35], ⟨47, true, (139673/1000000)⟩⟩, ⟨.polynomial 23, [20, 47, 9, 26, 13, 25, 38], ⟨367, true, (52783/500000)⟩⟩, ⟨.polynomial 25, [23, 1, 3], ⟨34, true, (452367/1000000)⟩⟩, ⟨.polynomial 26, [16, 26, 56], ⟨13, true, (386451/1000000)⟩⟩, ⟨.polynomial 56, [24, 67, 5], ⟨234, true, (359261/1000000)⟩⟩, ⟨.polynomial 30, [25, 11, 59], ⟨235, true, (6637/15625)⟩⟩, ⟨.polynomial 33, [7, 57, 8], ⟨349, true, (358633/1000000)⟩⟩, ⟨.polynomial 34, [61, 5, 31], ⟨356, true, (355281/1000000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (355281/1000000)⟩, ⟨349, true, (358633/1000000)⟩, ⟨235, true, (6637/15625)⟩, ⟨234, true, (359261/1000000)⟩, ⟨13, true, (386451/1000000)⟩, ⟨34, true, (452367/1000000)⟩, ⟨367, true, (52783/500000)⟩, ⟨47, true, (139673/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 0, 75, 21, 74, 17, 55], ⟨169, true, (96829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 63, 35, 30, 75, 18, 56], ⟨179, true, (54061/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [53, 63, 33, 23, 28, 3, 58], ⟨469, true, (46013/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [53, 39, 78, 79, 8, 30], ⟨36, true, (32843/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [54, 40, 79, 80, 84, 7, 6], ⟨236, true, (88547/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [52, 2, 78, 81, 35, 76, 29], ⟨267, true, (64931/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [50, 15, 77, 34, 85, 33, 41], ⟨57, true, (14691/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [51, 16, 78, 35, 84, 3, 83], ⟨67, true, (20607/200000)⟩⟩]
def state60 : List Endpoint := [⟨67, true, (20607/200000)⟩, ⟨57, true, (14691/40000)⟩, ⟨267, true, (64931/500000)⟩, ⟨236, true, (88547/500000)⟩, ⟨36, true, (32843/200000)⟩, ⟨469, true, (46013/250000)⟩, ⟨179, true, (54061/500000)⟩, ⟨169, true, (96829/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [52, 17, 79, 36, 78, 8, 44], ⟨567, true, (31347/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [53, 18, 80, 37, 34, 32, 66], ⟨579, true, (34557/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 71, 79, 5, 35, 33, 65], ⟨569, true, (83549/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 72, 80, 6, 35, 70, 9], ⟨679, true, (67137/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 27, 79, 7, 90, 16, 86], ⟨16, true, (129243/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [53, 26, 82, 83, 84, 32, 24], ⟨467, true, (51627/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [52, 5, 20, 76, 94, 93, 91], ⟨27, true, (125051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [53, 6, 21, 77, 79, 73, 37], ⟨478, true, (32031/250000)⟩⟩]
def state61 : List Endpoint := [⟨478, true, (32031/250000)⟩, ⟨27, true, (125051/1000000)⟩, ⟨467, true, (51627/500000)⟩, ⟨16, true, (129243/1000000)⟩, ⟨679, true, (67137/500000)⟩, ⟨569, true, (83549/500000)⟩, ⟨579, true, (34557/200000)⟩, ⟨567, true, (31347/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [53, 70, 34, 7, 43, 12, 36], ⟨37, true, (205277/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [54, 71, 35, 8, 19, 12, 89], ⟨237, true, (2482/15625)⟩⟩, ⟨.polynomial 36, [10, 24], ⟨35, true, (715451/1000000)⟩⟩, ⟨.polynomial 37, [11, 73], ⟨58, true, (140577/200000)⟩⟩, ⟨.polynomial 38, [3, 27, 29], ⟨34, true, (452381/1000000)⟩⟩, ⟨.polynomial 39, [17, 8, 82], ⟨13, true, (193229/500000)⟩⟩, ⟨.polynomial 40, [29, 34, 6], ⟨48, true, (417/1000)⟩⟩, ⟨.polynomial 41, [99, 96, 20], ⟨49, true, (92513/250000)⟩⟩]
def state62 : List Endpoint := [⟨49, true, (92513/250000)⟩, ⟨48, true, (417/1000)⟩, ⟨13, true, (193229/500000)⟩, ⟨34, true, (452381/1000000)⟩, ⟨58, true, (140577/200000)⟩, ⟨35, true, (715451/1000000)⟩, ⟨237, true, (2482/15625)⟩, ⟨37, true, (205277/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨49, true, (92513/250000)⟩, ⟨48, true, (417/1000)⟩, ⟨13, true, (193229/500000)⟩, ⟨34, true, (452381/1000000)⟩, ⟨58, true, (140577/200000)⟩, ⟨35, true, (715451/1000000)⟩, ⟨237, true, (2482/15625)⟩, ⟨37, true, (205277/1000000)⟩, ⟨478, true, (32031/250000)⟩, ⟨27, true, (125051/1000000)⟩, ⟨467, true, (51627/500000)⟩, ⟨16, true, (129243/1000000)⟩, ⟨679, true, (67137/500000)⟩, ⟨569, true, (83549/500000)⟩, ⟨579, true, (34557/200000)⟩, ⟨567, true, (31347/200000)⟩, ⟨67, true, (20607/200000)⟩, ⟨57, true, (14691/40000)⟩, ⟨267, true, (64931/500000)⟩, ⟨469, true, (46013/250000)⟩, ⟨169, true, (96829/1000000)⟩, ⟨367, true, (52783/500000)⟩, ⟨246, true, (42721/250000)⟩, ⟨347, true, (107431/1000000)⟩, ⟨358, true, (49619/500000)⟩, ⟨45, true, (195133/500000)⟩, ⟨456, true, (102133/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 30, 32, 33, 40, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 43, [22, 55, 19], ⟨249, true, (6999/15625)⟩⟩, ⟨.polynomial 45, [59, 56, 14], ⟨259, true, (176549/500000)⟩⟩, ⟨.polynomial 47, [20, 57, 14], ⟨279, true, (22321/62500)⟩⟩, ⟨.polynomial 57, [26, 24, 13], ⟨346, true, (316251/1000000)⟩⟩, ⟨.polynomial 49, [54, 51, 18], ⟨359, true, (71757/200000)⟩⟩, ⟨.polynomial 3, [8, 68, 10, 69, 43], ⟨36, true, (164219/1000000)⟩⟩, ⟨.polynomial 4, [70, 10, 7, 69, 44], ⟨68, true, (157477/1000000)⟩⟩, ⟨.polynomial 5, [75, 31, 12, 67, 39], ⟨38, true, (5031/50000)⟩⟩]
def state63 : List Endpoint := [⟨38, true, (5031/50000)⟩, ⟨68, true, (157477/1000000)⟩, ⟨36, true, (164219/1000000)⟩, ⟨359, true, (71757/200000)⟩, ⟨346, true, (316251/1000000)⟩, ⟨279, true, (22321/62500)⟩, ⟨259, true, (176549/500000)⟩, ⟨249, true, (6999/15625)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 59, [33, 58, 25, 62, 48], ⟨457, true, (93161/1000000)⟩⟩, ⟨.polynomial 6, [11, 52, 71, 60, 44], ⟨139, true, (32273/250000)⟩⟩, ⟨.polynomial 8, [2, 56, 14, 62, 46], ⟨358, true, (99239/1000000)⟩⟩, ⟨.polynomial 52, [60, 11, 31, 14, 1, 75, 48], ⟨369, true, (119821/1000000)⟩⟩, ⟨.polynomial 53, [66, 21, 37, 18, 17, 71, 53], ⟨257, true, (172949/1000000)⟩⟩, ⟨.polynomial 58, [66, 68, 62, 12, 9, 69, 43], ⟨146, true, (159801/1000000)⟩⟩, ⟨.polynomial 13, [30, 3, 56, 19, 7, 64, 42], ⟨78, true, (74603/500000)⟩⟩, ⟨.polynomial 15, [74, 10, 12, 69, 14, 65, 47], ⟨479, true, (79107/500000)⟩⟩]
def state64 : List Endpoint := [⟨479, true, (79107/500000)⟩, ⟨78, true, (74603/500000)⟩, ⟨146, true, (159801/1000000)⟩, ⟨257, true, (172949/1000000)⟩, ⟨369, true, (119821/1000000)⟩, ⟨358, true, (99239/1000000)⟩, ⟨139, true, (32273/250000)⟩, ⟨457, true, (93161/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 54, [41, 64, 62, 23, 17, 66, 50], ⟨347, true, (21487/200000)⟩⟩, ⟨.polynomial 22, [85, 8, 22, 76, 84, 0, 49], ⟨47, true, (139677/1000000)⟩⟩, ⟨.polynomial 23, [23, 60, 7, 34, 10, 33, 52], ⟨367, true, (105571/1000000)⟩⟩, ⟨.polynomial 25, [26, 1, 2], ⟨34, true, (452389/1000000)⟩⟩, ⟨.polynomial 26, [14, 31, 69], ⟨13, true, (193231/500000)⟩⟩, ⟨.polynomial 28, [3, 6, 29], ⟨48, true, (417007/1000000)⟩⟩, ⟨.polynomial 56, [28, 81, 5], ⟨234, true, (359283/1000000)⟩⟩, ⟨.polynomial 30, [29, 10, 73], ⟨235, true, (424797/1000000)⟩⟩]
def state65 : List Endpoint := [⟨235, true, (424797/1000000)⟩, ⟨234, true, (359283/1000000)⟩, ⟨48, true, (417007/1000000)⟩, ⟨13, true, (193231/500000)⟩, ⟨34, true, (452389/1000000)⟩, ⟨367, true, (105571/1000000)⟩, ⟨47, true, (139677/1000000)⟩, ⟨347, true, (21487/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 33, [7, 71, 8], ⟨349, true, (358649/1000000)⟩⟩, ⟨.polynomial 34, [75, 6, 40], ⟨356, true, (177653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 76, 43, 33, 30, 15], ⟨578, true, (116163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [66, 76, 38, 21, 27, 2, 71], ⟨469, true, (9203/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [66, 54, 91, 92, 8, 33], ⟨36, true, (8211/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [67, 55, 92, 93, 7, 33], ⟨68, true, (78739/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [68, 56, 93, 94, 98, 7, 6], ⟨236, true, (177101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [64, 14, 90, 37, 98, 36, 56], ⟨57, true, (4591/12500)⟩⟩]
def state66 : List Endpoint := [⟨57, true, (4591/12500)⟩, ⟨236, true, (177101/1000000)⟩, ⟨68, true, (78739/500000)⟩, ⟨36, true, (8211/50000)⟩, ⟨469, true, (9203/50000)⟩, ⟨578, true, (116163/1000000)⟩, ⟨356, true, (177653/500000)⟩, ⟨349, true, (358649/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨57, true, (4591/12500)⟩, ⟨236, true, (177101/1000000)⟩, ⟨68, true, (78739/500000)⟩, ⟨36, true, (8211/50000)⟩, ⟨469, true, (9203/50000)⟩, ⟨578, true, (116163/1000000)⟩, ⟨356, true, (177653/500000)⟩, ⟨235, true, (424797/1000000)⟩, ⟨48, true, (417007/1000000)⟩, ⟨13, true, (193231/500000)⟩, ⟨367, true, (105571/1000000)⟩, ⟨47, true, (139677/1000000)⟩, ⟨347, true, (21487/200000)⟩, ⟨479, true, (79107/500000)⟩, ⟨146, true, (159801/1000000)⟩, ⟨369, true, (119821/1000000)⟩, ⟨358, true, (99239/1000000)⟩, ⟨38, true, (5031/50000)⟩, ⟨359, true, (71757/200000)⟩, ⟨259, true, (176549/500000)⟩, ⟨58, true, (140577/200000)⟩, ⟨35, true, (715451/1000000)⟩, ⟨237, true, (2482/15625)⟩, ⟨478, true, (32031/250000)⟩, ⟨67, true, (20607/200000)⟩, ⟨169, true, (96829/1000000)⟩, ⟨45, true, (195133/500000)⟩, ⟨456, true, (102133/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 16, 18, 20, 21, 24, 27, 30, 36, 37, 38, 40, 48, 52, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [34, 12, 54, 22, 53, 6, 27], ⟨567, true, (156741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [35, 13, 55, 23, 20, 19, 44], ⟨579, true, (172791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [34, 49, 54, 3, 21, 20, 44], ⟨569, true, (83551/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [34, 18, 54, 4, 64, 12, 60], ⟨16, true, (32311/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [34, 17, 49, 16, 51, 18, 29], ⟨167, true, (20203/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [34, 4, 15, 53, 68, 67, 65], ⟨27, true, (31263/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [34, 47, 11, 5, 27, 9, 23], ⟨37, true, (205281/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [35, 48, 12, 6, 14, 8, 62], ⟨237, true, (79427/500000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (79427/500000)⟩, ⟨37, true, (205281/1000000)⟩, ⟨27, true, (31263/250000)⟩, ⟨167, true, (20203/200000)⟩, ⟨16, true, (32311/250000)⟩, ⟨569, true, (83551/500000)⟩, ⟨579, true, (172791/1000000)⟩, ⟨567, true, (156741/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 36, [32, 18], ⟨35, true, (11179/15625)⟩⟩, ⟨.polynomial 38, [2, 20, 21], ⟨34, true, (452393/1000000)⟩⟩, ⟨.polynomial 39, [13, 6, 57], ⟨13, true, (12077/31250)⟩⟩, ⟨.polynomial 41, [70, 67, 15], ⟨49, true, (18503/50000)⟩⟩, ⟨.polynomial 60, [8, 36, 7], ⟨17, true, (166647/500000)⟩⟩, ⟨.polynomial 45, [66, 64, 10], ⟨259, true, (176551/500000)⟩⟩, ⟨.polynomial 49, [62, 59, 12], ⟨359, true, (358791/1000000)⟩⟩, ⟨.polynomial 3, [5, 73, 6, 74, 53], ⟨36, true, (82111/500000)⟩⟩]
def state68 : List Endpoint := [⟨36, true, (82111/500000)⟩, ⟨359, true, (358791/1000000)⟩, ⟨259, true, (176551/500000)⟩, ⟨17, true, (166647/500000)⟩, ⟨49, true, (18503/50000)⟩, ⟨13, true, (12077/31250)⟩, ⟨34, true, (452393/1000000)⟩, ⟨35, true, (11179/15625)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 5, [79, 32, 7, 71, 49], ⟨38, true, (100621/1000000)⟩⟩, ⟨.polynomial 59, [43, 65, 17, 67, 56], ⟨457, true, (46581/500000)⟩⟩, ⟨.polynomial 6, [7, 60, 75, 67, 54], ⟨139, true, (129093/1000000)⟩⟩, ⟨.polynomial 52, [66, 7, 44, 9, 0, 78, 56], ⟨369, true, (119823/1000000)⟩⟩, ⟨.polynomial 53, [70, 14, 46, 12, 11, 74, 60], ⟨257, true, (21619/125000)⟩⟩, ⟨.polynomial 13, [45, 37, 62, 12, 23, 69, 50], ⟨78, true, (149207/1000000)⟩⟩, ⟨.polynomial 54, [48, 68, 66, 15, 30, 70, 57], ⟨347, true, (26859/250000)⟩⟩, ⟨.polynomial 22, [86, 5, 14, 77, 85, 0, 56], ⟨47, true, (69839/500000)⟩⟩]
def state69 : List Endpoint := [⟨47, true, (69839/500000)⟩, ⟨347, true, (26859/250000)⟩, ⟨78, true, (149207/1000000)⟩, ⟨257, true, (21619/125000)⟩, ⟨369, true, (119823/1000000)⟩, ⟨139, true, (129093/1000000)⟩, ⟨457, true, (46581/500000)⟩, ⟨38, true, (100621/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨47, true, (69839/500000)⟩, ⟨347, true, (26859/250000)⟩, ⟨78, true, (149207/1000000)⟩, ⟨257, true, (21619/125000)⟩, ⟨369, true, (119823/1000000)⟩, ⟨38, true, (100621/1000000)⟩, ⟨36, true, (82111/500000)⟩, ⟨359, true, (358791/1000000)⟩, ⟨259, true, (176551/500000)⟩, ⟨17, true, (166647/500000)⟩, ⟨35, true, (11179/15625)⟩, ⟨237, true, (79427/500000)⟩, ⟨16, true, (32311/250000)⟩, ⟨567, true, (156741/1000000)⟩, ⟨68, true, (78739/500000)⟩, ⟨578, true, (116163/1000000)⟩, ⟨358, true, (99239/1000000)⟩, ⟨58, true, (140577/200000)⟩, ⟨478, true, (32031/250000)⟩, ⟨67, true, (20607/200000)⟩, ⟨456, true, (102133/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 15, 16, 20, 23, 26, 29, 40, 44, 47, 48, 51, 52, 55, 58, 59, 62, 65, 66, 71, 72, 75, 77, 78, 79, 81, 82, 83, 85, 87] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 23, [10, 26, 16, 19, 5, 13, 24], ⟨367, true, (26393/250000)⟩⟩, ⟨.polynomial 26, [7, 13, 29], ⟨13, true, (193233/500000)⟩⟩, ⟨.polynomial 28, [2, 4, 20], ⟨48, true, (417009/1000000)⟩⟩, ⟨.polynomial 56, [14, 35, 4], ⟨234, true, (35929/100000)⟩⟩, ⟨.polynomial 30, [15, 7, 33], ⟨235, true, (212403/500000)⟩⟩, ⟨.polynomial 34, [34, 4, 18], ⟨356, true, (355313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [31, 26, 41, 42, 44, 2, 1], ⟨236, true, (177103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [30, 8, 39, 18, 38, 1, 27], ⟨567, true, (156743/1000000)⟩⟩]
def state70 : List Endpoint := [⟨567, true, (156743/1000000)⟩, ⟨236, true, (177103/1000000)⟩, ⟨356, true, (355313/1000000)⟩, ⟨235, true, (212403/500000)⟩, ⟨234, true, (35929/100000)⟩, ⟨48, true, (417009/1000000)⟩, ⟨13, true, (193233/500000)⟩, ⟨367, true, (26393/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [30, 12, 38, 1, 45, 6, 42], ⟨16, true, (25849/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [30, 35, 24, 1, 4, 2, 42], ⟨237, true, (19857/125000)⟩⟩]
def state71 : List Endpoint := [⟨237, true, (19857/125000)⟩, ⟨16, true, (25849/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-11179/15625),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-193233/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-417009/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-140577/200000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-35929/100000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-212403/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-176551/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-358791/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-25849/200000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-78739/500000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-19857/125000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-32031/250000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-166647/500000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-149207/1000000),[])]
def factor16 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-20607/200000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (11179/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((11179/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (193233/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((193233/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (417009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((417009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (140577/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((140577/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (35929/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((35929/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (212403/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((212403/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (176551/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((176551/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (358791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((358791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (25849/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((25849/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (78739/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((78739/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (19857/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((19857/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (32031/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((32031/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (166647/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((166647/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (149207/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((149207/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨67, true, (20607/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((20607/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(108893/250000)), ((31/251),(451689/1000000)), ((295591/500000),(220/251)), ((270257/500000),(220/251)), ((270257/500000),(220/251)), ((141107/250000),(220/251)), ((43301/200000),(1159/2500)), ((30679/100000),(110777/200000)), ((505983/1000000),(156699/200000)), ((276373/1000000),(110777/200000)), ((760701/1000000),1), ((31/251),(444699/1000000)), ((31/251),(64713/125000)), ((182977/250000),1)]

def box0 : Box := [((31/251),(108893/250000)), ((31/251),(466577/1000000)), ((270491/500000),(220/251)), ((270257/500000),(220/251)), ((529671/1000000),(220/251)), ((141107/250000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((760701/1000000),1), ((31/251),(225637/500000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(270491/500000)⟩, ⟨1,0,false,(108893/250000)⟩, ⟨1,5,true,(141107/250000)⟩, ⟨2,3,true,(270257/500000)⟩, ⟨2,11,false,(229743/500000)⟩, ⟨3,10,true,(760701/1000000)⟩, ⟨3,11,false,(225637/500000)⟩, ⟨4,1,false,(466577/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(108893/250000)), ((31/251),(451689/1000000)), ((548311/1000000),(220/251)), ((270257/500000),(220/251)), ((529671/1000000),(220/251)), ((141107/250000),(220/251)), ((85821/500000),(503721/1000000)), ((280983/1000000),(149687/250000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((760701/1000000),1), ((31/251),(225637/500000)), ((31/251),(64713/125000)), ((182977/250000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(451689/1000000)⟩, ⟨5,2,true,(548311/1000000)⟩, ⟨6,12,false,(523393/1000000)⟩, ⟨7,12,false,(64713/125000)⟩, ⟨8,13,true,(182977/250000)⟩, ⟨9,6,true,(85821/500000)⟩, ⟨10,7,false,(149687/250000)⟩, ⟨11,7,true,(280983/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(108893/250000)), ((31/251),(451689/1000000)), ((548311/1000000),(220/251)), ((270257/500000),(220/251)), ((529671/1000000),(220/251)), ((141107/250000),(220/251)), ((43301/200000),(503721/1000000)), ((144041/500000),(149687/250000)), ((251161/500000),(414923/500000)), ((34089/125000),(150059/250000)), ((760701/1000000),1), ((31/251),(225637/500000)), ((31/251),(64713/125000)), ((182977/250000),1)]
def cutGroup2 : List Cut := [⟨12,9,true,(210967/1000000)⟩, ⟨13,8,false,(414923/500000)⟩, ⟨14,8,true,(110657/250000)⟩, ⟨15,9,true,(34089/125000)⟩, ⟨16,7,true,(144041/500000)⟩, ⟨17,8,true,(251161/500000)⟩, ⟨17,9,false,(150059/250000)⟩, ⟨18,6,true,(43301/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(108893/250000)), ((31/251),(451689/1000000)), ((295591/500000),(220/251)), ((270257/500000),(220/251)), ((270257/500000),(220/251)), ((141107/250000),(220/251)), ((43301/200000),(120577/250000)), ((296243/1000000),(110777/200000)), ((251161/500000),(156699/200000)), ((276373/1000000),(150059/250000)), ((760701/1000000),1), ((31/251),(444699/1000000)), ((31/251),(64713/125000)), ((182977/250000),1)]
def cutGroup3 : List Cut := [⟨19,8,false,(156699/200000)⟩, ⟨20,4,true,(270257/500000)⟩, ⟨0,2,true,(295591/500000)⟩, ⟨3,11,false,(444699/1000000)⟩, ⟨10,6,false,(120577/250000)⟩, ⟨10,7,false,(110777/200000)⟩, ⟨21,7,true,(296243/1000000)⟩, ⟨22,9,true,(276373/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨16,7,true,(30679/100000)⟩, ⟨17,8,true,(505983/1000000)⟩, ⟨17,9,false,(110777/200000)⟩, ⟨10,6,false,(1159/2500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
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
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (5,7,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5073654711569/62750000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-104371289/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((45725604727/502000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5335766726631/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((9195241/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-155479697829/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1110564285089/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-3173494677/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4975887741/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-21239928727/502000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-745925725047/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-140939144619/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht12 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨568, false, (4183846091/6300100000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (33131449/50200000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨37, false, (5972380859/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (1336789843/12600200000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (233104311/787512500)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (23219609258637/62750000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5512869717/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (4183846091/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((4183846091/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25790506429/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25790506429/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51914592109/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51914592109/63001000000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (25987630283/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25987630283/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,5) true (40856233141701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((40856233141701/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((5972380859/12600200000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (12947296433/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12947296433/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1336789843/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1336789843/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (68619861/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-68619861/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (34102587/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-34102587/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (233104311/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-233104311/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (276813154627/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-276813154627/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (23219609258637/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-23219609258637/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5512869717/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5512869717/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [69, 66, 28], ⟨45, true, (73023/250000)⟩⟩, ⟨.polynomial 1, [80, 65, 78, 71, 18], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [75, 68, 74, 71, 16], ⟨36, true, (75991/500000)⟩⟩, ⟨.polynomial 3, [72, 67, 71, 69, 17], ⟨68, true, (138979/1000000)⟩⟩, ⟨.polynomial 4, [83, 39, 76, 59, 11], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [76, 26, 67, 43, 15], ⟨139, true, (2909/25000)⟩⟩, ⟨.polynomial 6, [60, 39, 54, 47, 12], ⟨146, true, (4831/31250)⟩⟩, ⟨.polynomial 7, [72, 36, 66, 43, 22], ⟨579, true, (109483/1000000)⟩⟩]
def state0 : List Endpoint := [⟨579, true, (109483/1000000)⟩, ⟨146, true, (4831/31250)⟩, ⟨139, true, (2909/25000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (138979/1000000)⟩, ⟨36, true, (75991/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨45, true, (73023/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 34, 72, 47, 20], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 9, [42, 76, 29, 82, 3, 78, 22], ⟨369, true, (23633/250000)⟩⟩, ⟨.polynomial 10, [9, 54, 36, 84, 74, 63, 22], ⟨257, true, (33319/250000)⟩⟩, ⟨.polynomial 11, [53, 9, 10, 66, 83, 63, 29], ⟨258, true, (2841/10000)⟩⟩, ⟨.polynomial 12, [50, 57, 45, 61, 49, 58, 17], ⟨156, true, (2132/15625)⟩⟩, ⟨.polynomial 13, [74, 4, 32, 85, 9, 49, 15], ⟨78, true, (26229/200000)⟩⟩, ⟨.polynomial 14, [68, 50, 61, 56, 67, 52, 21], ⟨147, true, (181669/1000000)⟩⟩, ⟨.polynomial 15, [68, 49, 58, 57, 66, 51, 22], ⟨479, true, (116779/1000000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (116779/1000000)⟩, ⟨147, true, (181669/1000000)⟩, ⟨78, true, (26229/200000)⟩, ⟨156, true, (2132/15625)⟩, ⟨258, true, (2841/10000)⟩, ⟨257, true, (33319/250000)⟩, ⟨369, true, (23633/250000)⟩, ⟨358, true, (97719/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [94, 49, 85, 73, 91, 57, 32], ⟨246, true, (28111/200000)⟩⟩, ⟨.polynomial 17, [16, 50, 83, 58, 86, 55, 33], ⟨456, true, (97393/500000)⟩⟩, ⟨.polynomial 18, [84, 50, 79, 56, 83, 51, 34], ⟨567, true, (25893/200000)⟩⟩, ⟨.polynomial 19, [2, 13, 64, 60, 70, 52, 25], ⟨469, true, (143071/1000000)⟩⟩, ⟨.polynomial 20, [70, 14, 65, 58, 69, 53, 26], ⟨569, true, (132757/1000000)⟩⟩, ⟨.polynomial 21, [98, 44, 9, 90, 19, 3, 30], ⟨246, true, (17737/125000)⟩⟩, ⟨.polynomial 22, [101, 49, 94, 75, 99, 62, 29], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 23, [95, 42, 14, 84, 18, 4, 32], ⟨367, true, (49181/500000)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (49181/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨246, true, (17737/125000)⟩, ⟨569, true, (132757/1000000)⟩, ⟨469, true, (143071/1000000)⟩, ⟨567, true, (25893/200000)⟩, ⟨456, true, (97393/500000)⟩, ⟨246, true, (28111/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [96, 43, 60, 20, 89, 55, 24], ⟨37, true, (77861/500000)⟩⟩, ⟨.polynomial 25, [0, 2, 65], ⟨34, true, (380381/1000000)⟩⟩, ⟨.polynomial 26, [23, 89, 59], ⟨13, true, (168991/500000)⟩⟩, ⟨.polynomial 27, [96, 93, 9], ⟨45, true, (190393/500000)⟩⟩, ⟨.polynomial 28, [5, 14, 50], ⟨48, true, (88951/250000)⟩⟩, ⟨.polynomial 29, [95, 90, 10], ⟨57, true, (63093/200000)⟩⟩, ⟨.polynomial 30, [86, 19, 66], ⟨235, true, (79819/250000)⟩⟩, ⟨.polynomial 31, [9, 76, 11], ⟨249, true, (377967/1000000)⟩⟩]
def state3 : List Endpoint := [⟨249, true, (377967/1000000)⟩, ⟨235, true, (79819/250000)⟩, ⟨57, true, (63093/200000)⟩, ⟨48, true, (88951/250000)⟩, ⟨45, true, (190393/500000)⟩, ⟨13, true, (168991/500000)⟩, ⟨34, true, (380381/1000000)⟩, ⟨37, true, (77861/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82, 77, 11], ⟨259, true, (318757/1000000)⟩⟩, ⟨.polynomial 33, [73, 62, 17], ⟨349, true, (302779/1000000)⟩⟩, ⟨.polynomial 34, [70, 10, 15], ⟨356, true, (320827/1000000)⟩⟩, ⟨.polynomial 35, [71, 64, 27], ⟨359, true, (295483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 1, 102, 33, 98, 30, 57], ⟨169, true, (47739/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [54, 73, 7, 12, 101, 28], ⟨578, true, (108807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 74, 8, 13, 100, 32, 59], ⟨179, true, (101407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [55, 72, 102, 36, 98, 68, 0], ⟨679, true, (24229/200000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (24229/200000)⟩, ⟨179, true, (101407/1000000)⟩, ⟨578, true, (108807/1000000)⟩, ⟨169, true, (47739/500000)⟩, ⟨359, true, (295483/1000000)⟩, ⟨356, true, (320827/1000000)⟩, ⟨349, true, (302779/1000000)⟩, ⟨259, true, (318757/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨679, true, (24229/200000)⟩, ⟨578, true, (108807/1000000)⟩, ⟨169, true, (47739/500000)⟩, ⟨359, true, (295483/1000000)⟩, ⟨356, true, (320827/1000000)⟩, ⟨349, true, (302779/1000000)⟩, ⟨259, true, (318757/1000000)⟩, ⟨249, true, (377967/1000000)⟩, ⟨235, true, (79819/250000)⟩, ⟨57, true, (63093/200000)⟩, ⟨48, true, (88951/250000)⟩, ⟨45, true, (190393/500000)⟩, ⟨13, true, (168991/500000)⟩, ⟨34, true, (380381/1000000)⟩, ⟨367, true, (49181/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨246, true, (17737/125000)⟩, ⟨456, true, (97393/500000)⟩, ⟨479, true, (116779/1000000)⟩, ⟨147, true, (181669/1000000)⟩, ⟨78, true, (26229/200000)⟩, ⟨156, true, (2132/15625)⟩, ⟨257, true, (33319/250000)⟩, ⟨369, true, (23633/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨146, true, (4831/31250)⟩, ⟨38, true, (243/2500)⟩, ⟨28, true, (103239/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 24, 25, 26, 27, 29, 30, 31, 33, 35, 38, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 63, 64, 65, 66, 67, 69, 70, 72, 73, 76, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 93, 94, 95, 98, 100, 102, 103, 104, 106, 109, 112, 114, 115, 116, 117, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [40, 17, 75, 76, 13, 77], ⟨36, true, (7673/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [41, 18, 76, 77, 11, 75], ⟨68, true, (2999/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [42, 19, 77, 78, 84, 72, 10], ⟨236, true, (151887/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [43, 20, 78, 79, 45, 63], ⟨356, false, (608463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [44, 21, 79, 80, 39, 53], ⟨568, false, (612821/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [44, 30, 78, 81, 83, 72, 69], ⟨267, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [41, 7, 26, 15, 88, 14, 75], ⟨237, true, (15857/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [41, 65, 74, 0, 88, 84, 18], ⟨57, true, (178521/500000)⟩⟩]
def state5 : List Endpoint := [⟨57, true, (178521/500000)⟩, ⟨237, true, (15857/125000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨236, true, (151887/1000000)⟩, ⟨68, true, (2999/20000)⟩, ⟨36, true, (7673/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [42, 66, 75, 1, 87, 7, 84], ⟨67, true, (101519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [43, 67, 76, 2, 75, 13, 26], ⟨567, true, (144667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [44, 68, 77, 3, 16, 13, 58], ⟨579, true, (153343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [43, 65, 76, 8, 18, 16, 58], ⟨469, true, (32543/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [44, 66, 77, 9, 18, 15, 57], ⟨569, true, (153343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 36, 75, 10, 93, 25, 85], ⟨16, true, (123257/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [44, 35, 79, 80, 81, 64, 33], ⟨467, true, (103007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 33, 66, 73, 69, 40, 17], ⟨167, true, (100277/1000000)⟩⟩]
def state6 : List Endpoint := [⟨167, true, (100277/1000000)⟩, ⟨467, true, (103007/1000000)⟩, ⟨16, true, (123257/1000000)⟩, ⟨569, true, (153343/1000000)⟩, ⟨469, true, (32543/200000)⟩, ⟨579, true, (153343/1000000)⟩, ⟨567, true, (144667/1000000)⟩, ⟨67, true, (101519/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [12, 6, 30, 71, 73, 65, 62], ⟨478, true, (121429/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [12, 61, 18, 7, 98, 96, 44], ⟨27, true, (123643/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [13, 62, 19, 8, 95, 17, 44], ⟨37, true, (197757/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [14, 63, 20, 9, 93, 17], ⟨78, true, (131943/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [15, 64, 21, 10, 28, 17, 89], ⟨237, true, (68897/500000)⟩⟩, ⟨.polynomial 36, [12, 35], ⟨35, true, (706731/1000000)⟩⟩, ⟨.polynomial 37, [13, 66], ⟨58, true, (701369/1000000)⟩⟩, ⟨.polynomial 38, [4, 38, 81], ⟨34, true, (26401/62500)⟩⟩]
def state7 : List Endpoint := [⟨34, true, (26401/62500)⟩, ⟨58, true, (701369/1000000)⟩, ⟨35, true, (706731/1000000)⟩, ⟨237, true, (68897/500000)⟩, ⟨78, true, (131943/1000000)⟩, ⟨37, true, (197757/1000000)⟩, ⟨27, true, (123643/1000000)⟩, ⟨478, true, (121429/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [23, 10, 78], ⟨13, true, (369717/1000000)⟩⟩, ⟨.polynomial 40, [40, 5, 8], ⟨48, true, (385031/1000000)⟩⟩, ⟨.polynomial 41, [102, 97, 14], ⟨49, true, (69743/200000)⟩⟩, ⟨.polynomial 42, [6, 49, 82], ⟨235, true, (36407/100000)⟩⟩, ⟨.polynomial 43, [44, 90, 16], ⟨249, true, (397611/1000000)⟩⟩, ⟨.polynomial 44, [51, 90, 30], ⟨258, true, (335083/1000000)⟩⟩, ⟨.polynomial 45, [96, 92, 17], ⟨259, true, (339343/1000000)⟩⟩, ⟨.polynomial 46, [96, 25, 15], ⟨127, true, (309249/1000000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (309249/1000000)⟩, ⟨259, true, (339343/1000000)⟩, ⟨258, true, (335083/1000000)⟩, ⟨249, true, (397611/1000000)⟩, ⟨235, true, (36407/100000)⟩, ⟨49, true, (69743/200000)⟩, ⟨48, true, (385031/1000000)⟩, ⟨13, true, (369717/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨127, true, (309249/1000000)⟩, ⟨259, true, (339343/1000000)⟩, ⟨258, true, (335083/1000000)⟩, ⟨249, true, (397611/1000000)⟩, ⟨235, true, (36407/100000)⟩, ⟨49, true, (69743/200000)⟩, ⟨48, true, (385031/1000000)⟩, ⟨13, true, (369717/1000000)⟩, ⟨34, true, (26401/62500)⟩, ⟨58, true, (701369/1000000)⟩, ⟨35, true, (706731/1000000)⟩, ⟨237, true, (68897/500000)⟩, ⟨37, true, (197757/1000000)⟩, ⟨27, true, (123643/1000000)⟩, ⟨478, true, (121429/1000000)⟩, ⟨467, true, (103007/1000000)⟩, ⟨16, true, (123257/1000000)⟩, ⟨579, true, (153343/1000000)⟩, ⟨567, true, (144667/1000000)⟩, ⟨67, true, (101519/1000000)⟩, ⟨57, true, (178521/500000)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨679, true, (24229/200000)⟩, ⟨169, true, (47739/500000)⟩, ⟨45, true, (190393/500000)⟩, ⟨367, true, (49181/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨146, true, (4831/31250)⟩, ⟨38, true, (243/2500)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 21, 22, 23, 24, 26, 27, 28, 32, 34, 43, 46, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 97, 98, 99, 100, 101, 103, 104, 107, 108, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [21, 62, 24], ⟨279, true, (330117/1000000)⟩⟩, ⟨.polynomial 48, [58, 28, 19], ⟨356, true, (336029/1000000)⟩⟩, ⟨.polynomial 49, [59, 55, 19], ⟨359, true, (339343/1000000)⟩⟩, ⟨.polynomial 50, [18, 17, 50], ⟨468, true, (79359/250000)⟩⟩, ⟨.polynomial 1, [80, 13, 79, 34, 49], ⟨28, true, (52679/500000)⟩⟩, ⟨.polynomial 2, [13, 76, 15, 77, 48], ⟨36, true, (161283/1000000)⟩⟩, ⟨.polynomial 3, [78, 15, 12, 77, 49], ⟨68, true, (155177/1000000)⟩⟩, ⟨.polynomial 4, [83, 35, 17, 75, 43], ⟨38, true, (19871/200000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (19871/200000)⟩, ⟨68, true, (155177/1000000)⟩, ⟨36, true, (161283/1000000)⟩, ⟨28, true, (52679/500000)⟩, ⟨468, true, (79359/250000)⟩, ⟨359, true, (339343/1000000)⟩, ⟨356, true, (336029/1000000)⟩, ⟨279, true, (330117/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [28, 36, 17, 65, 53], ⟨578, true, (7139/62500)⟩⟩, ⟨.polynomial 5, [16, 57, 79, 67, 48], ⟨139, true, (129143/1000000)⟩⟩, ⟨.polynomial 8, [2, 61, 19, 69, 51], ⟨358, true, (19779/200000)⟩⟩, ⟨.polynomial 9, [67, 16, 36, 19, 1, 83, 53], ⟨369, true, (112581/1000000)⟩⟩, ⟨.polynomial 52, [73, 25, 38, 23, 22, 78, 58], ⟨257, true, (4059/25000)⟩⟩, ⟨.polynomial 12, [71, 75, 69, 14, 11, 76, 47], ⟨156, true, (4717/31250)⟩⟩, ⟨.polynomial 13, [33, 3, 61, 24, 7, 71, 37], ⟨78, true, (148237/1000000)⟩⟩, ⟨.polynomial 14, [82, 72, 15, 76, 81, 73, 51], ⟨147, true, (186631/1000000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (186631/1000000)⟩, ⟨78, true, (148237/1000000)⟩, ⟨156, true, (4717/31250)⟩, ⟨257, true, (4059/25000)⟩, ⟨369, true, (112581/1000000)⟩, ⟨358, true, (19779/200000)⟩, ⟨139, true, (129143/1000000)⟩, ⟨578, true, (7139/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [82, 13, 15, 77, 19, 73, 52], ⟨479, true, (29033/200000)⟩⟩, ⟨.polynomial 17, [43, 73, 88, 77, 89, 75, 61], ⟨456, true, (51821/250000)⟩⟩, ⟨.polynomial 18, [89, 73, 37, 76, 38, 74, 62], ⟨567, true, (147519/1000000)⟩⟩, ⟨.polynomial 53, [45, 73, 70, 31, 25, 76, 57], ⟨347, true, (102239/1000000)⟩⟩, ⟨.polynomial 21, [95, 16, 22, 92, 15, 2, 58], ⟨246, true, (80757/500000)⟩⟩, ⟨.polynomial 22, [97, 73, 31, 87, 96, 1, 57], ⟨47, true, (27331/200000)⟩⟩, ⟨.polynomial 23, [32, 69, 11, 41, 14, 3, 60], ⟨367, true, (103163/1000000)⟩⟩, ⟨.polynomial 54, [99, 14, 27, 8, 98, 77, 68], ⟨278, true, (1614/15625)⟩⟩]
def state11 : List Endpoint := [⟨278, true, (1614/15625)⟩, ⟨367, true, (103163/1000000)⟩, ⟨47, true, (27331/200000)⟩, ⟨246, true, (80757/500000)⟩, ⟨347, true, (102239/1000000)⟩, ⟨567, true, (147519/1000000)⟩, ⟨456, true, (51821/250000)⟩, ⟨479, true, (29033/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 25, [36, 2, 4], ⟨34, true, (436651/1000000)⟩⟩, ⟨.polynomial 26, [19, 41, 81], ⟨13, true, (18877/50000)⟩⟩, ⟨.polynomial 27, [98, 97, 8], ⟨45, true, (98321/250000)⟩⟩, ⟨.polynomial 55, [38, 93, 7], ⟨234, true, (333033/1000000)⟩⟩, ⟨.polynomial 30, [39, 15, 85], ⟨235, true, (196577/500000)⟩⟩, ⟨.polynomial 33, [9, 82, 12], ⟨349, true, (85101/250000)⟩⟩, ⟨.polynomial 34, [87, 7, 11], ⟨356, true, (171841/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 0, 102, 25, 101, 21, 79], ⟨169, true, (48417/500000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (48417/500000)⟩, ⟨356, true, (171841/500000)⟩, ⟨349, true, (85101/250000)⟩, ⟨235, true, (196577/500000)⟩, ⟨234, true, (333033/1000000)⟩, ⟨45, true, (98321/250000)⟩, ⟨13, true, (18877/50000)⟩, ⟨34, true, (436651/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [77, 89, 52, 44, 41, 21], ⟨578, true, (114703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 90, 53, 45, 103, 23, 81], ⟨179, true, (53861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [78, 90, 50, 28, 39, 4, 83], ⟨469, true, (175237/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [78, 17, 106, 107, 10, 45], ⟨36, true, (40829/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [79, 18, 107, 108, 112, 8, 7], ⟨236, true, (85079/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [77, 2, 106, 109, 50, 103, 36], ⟨267, true, (63119/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [76, 5, 23, 58, 114, 9, 106], ⟨237, true, (143763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [76, 19, 105, 0, 114, 49, 12], ⟨57, true, (182083/500000)⟩⟩]
def state13 : List Endpoint := [⟨57, true, (182083/500000)⟩, ⟨237, true, (143763/1000000)⟩, ⟨267, true, (63119/500000)⟩, ⟨236, true, (85079/500000)⟩, ⟨36, true, (40829/250000)⟩, ⟨469, true, (175237/1000000)⟩, ⟨179, true, (53861/500000)⟩, ⟨578, true, (114703/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨57, true, (182083/500000)⟩, ⟨237, true, (143763/1000000)⟩, ⟨267, true, (63119/500000)⟩, ⟨236, true, (85079/500000)⟩, ⟨36, true, (40829/250000)⟩, ⟨469, true, (175237/1000000)⟩, ⟨179, true, (53861/500000)⟩, ⟨578, true, (114703/1000000)⟩, ⟨169, true, (48417/500000)⟩, ⟨356, true, (171841/500000)⟩, ⟨235, true, (196577/500000)⟩, ⟨45, true, (98321/250000)⟩, ⟨13, true, (18877/50000)⟩, ⟨278, true, (1614/15625)⟩, ⟨367, true, (103163/1000000)⟩, ⟨47, true, (27331/200000)⟩, ⟨246, true, (80757/500000)⟩, ⟨347, true, (102239/1000000)⟩, ⟨456, true, (51821/250000)⟩, ⟨147, true, (186631/1000000)⟩, ⟨78, true, (148237/1000000)⟩, ⟨156, true, (4717/31250)⟩, ⟨257, true, (4059/25000)⟩, ⟨369, true, (112581/1000000)⟩, ⟨358, true, (19779/200000)⟩, ⟨38, true, (19871/200000)⟩, ⟨468, true, (79359/250000)⟩, ⟨359, true, (339343/1000000)⟩, ⟨279, true, (330117/1000000)⟩, ⟨259, true, (339343/1000000)⟩, ⟨35, true, (706731/1000000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨146, true, (4831/31250)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 36, 37, 39, 41, 50, 62, 63, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [40, 17, 68, 1, 75, 4, 74], ⟨67, true, (25727/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [41, 18, 69, 2, 68, 10, 19], ⟨567, true, (153217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [42, 19, 70, 3, 31, 29, 55], ⟨579, true, (165873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [41, 61, 69, 6, 32, 30, 54], ⟨569, true, (6497/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [42, 62, 70, 7, 32, 60, 10], ⟨679, true, (4069/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 28, 69, 8, 81, 17, 77], ⟨16, true, (64071/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [42, 27, 72, 73, 74, 61, 25], ⟨467, true, (103567/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [39, 5, 21, 66, 85, 84, 82], ⟨27, true, (24907/200000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (24907/200000)⟩, ⟨467, true, (103567/1000000)⟩, ⟨16, true, (64071/500000)⟩, ⟨679, true, (4069/31250)⟩, ⟨569, true, (6497/40000)⟩, ⟨579, true, (165873/1000000)⟩, ⟨567, true, (153217/1000000)⟩, ⟨67, true, (25727/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [40, 6, 22, 67, 69, 62, 34], ⟨478, true, (127303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [43, 6, 65, 68, 67, 30, 17], ⟨167, true, (10063/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [41, 60, 17, 8, 40, 14, 35], ⟨37, true, (407/2000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [42, 61, 18, 9, 21, 14, 81], ⟨237, true, (4781/31250)⟩⟩, ⟨.polynomial 36, [11, 26], ⟨35, true, (712921/1000000)⟩⟩, ⟨.polynomial 37, [12, 63], ⟨58, true, (351379/500000)⟩⟩, ⟨.polynomial 38, [3, 29, 31], ⟨34, true, (221197/500000)⟩⟩, ⟨.polynomial 39, [19, 9, 73], ⟨13, true, (192229/500000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (192229/500000)⟩, ⟨34, true, (221197/500000)⟩, ⟨58, true, (351379/500000)⟩, ⟨35, true, (712921/1000000)⟩, ⟨237, true, (4781/31250)⟩, ⟨37, true, (407/2000)⟩, ⟨167, true, (10063/100000)⟩, ⟨478, true, (127303/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 56, [90, 10, 49], ⟨14, true, (187867/500000)⟩⟩, ⟨.polynomial 40, [32, 37, 8], ⟨48, true, (82439/200000)⟩⟩, ⟨.polynomial 41, [92, 89, 23], ⟨49, true, (361237/1000000)⟩⟩, ⟨.polynomial 42, [7, 41, 78], ⟨235, true, (12761/31250)⟩⟩, ⟨.polynomial 43, [36, 84, 25], ⟨249, true, (429751/1000000)⟩⟩, ⟨.polynomial 44, [43, 34, 28], ⟨258, true, (380359/1000000)⟩⟩, ⟨.polynomial 45, [89, 86, 18], ⟨259, true, (13937/40000)⟩⟩, ⟨.polynomial 46, [89, 25, 13], ⟨127, true, (79967/250000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (79967/250000)⟩, ⟨259, true, (13937/40000)⟩, ⟨258, true, (380359/1000000)⟩, ⟨249, true, (429751/1000000)⟩, ⟨235, true, (12761/31250)⟩, ⟨49, true, (361237/1000000)⟩, ⟨48, true, (82439/200000)⟩, ⟨14, true, (187867/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [26, 88, 19], ⟨279, true, (174723/500000)⟩⟩, ⟨.polynomial 48, [84, 39, 23], ⟨356, true, (17469/50000)⟩⟩, ⟨.polynomial 49, [85, 82, 23], ⟨359, true, (351873/1000000)⟩⟩, ⟨.polynomial 50, [20, 18, 77], ⟨468, true, (32387/100000)⟩⟩, ⟨.polynomial 1, [106, 14, 105, 53, 76], ⟨28, true, (106191/1000000)⟩⟩, ⟨.polynomial 2, [14, 102, 16, 103, 75], ⟨36, true, (8251/50000)⟩⟩, ⟨.polynomial 3, [104, 16, 12, 103, 76], ⟨68, true, (31851/200000)⟩⟩, ⟨.polynomial 4, [109, 55, 18, 101, 70], ⟨38, true, (20053/200000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (20053/200000)⟩, ⟨68, true, (31851/200000)⟩, ⟨36, true, (8251/50000)⟩, ⟨28, true, (106191/1000000)⟩, ⟨468, true, (32387/100000)⟩, ⟨359, true, (351873/1000000)⟩, ⟨356, true, (17469/50000)⟩, ⟨279, true, (174723/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨38, true, (20053/200000)⟩, ⟨68, true, (31851/200000)⟩, ⟨36, true, (8251/50000)⟩, ⟨28, true, (106191/1000000)⟩, ⟨468, true, (32387/100000)⟩, ⟨359, true, (351873/1000000)⟩, ⟨356, true, (17469/50000)⟩, ⟨279, true, (174723/500000)⟩, ⟨127, true, (79967/250000)⟩, ⟨259, true, (13937/40000)⟩, ⟨258, true, (380359/1000000)⟩, ⟨249, true, (429751/1000000)⟩, ⟨235, true, (12761/31250)⟩, ⟨49, true, (361237/1000000)⟩, ⟨48, true, (82439/200000)⟩, ⟨14, true, (187867/500000)⟩, ⟨13, true, (192229/500000)⟩, ⟨34, true, (221197/500000)⟩, ⟨58, true, (351379/500000)⟩, ⟨35, true, (712921/1000000)⟩, ⟨237, true, (4781/31250)⟩, ⟨37, true, (407/2000)⟩, ⟨27, true, (24907/200000)⟩, ⟨16, true, (64071/500000)⟩, ⟨567, true, (153217/1000000)⟩, ⟨67, true, (25727/250000)⟩, ⟨57, true, (182083/500000)⟩, ⟨169, true, (48417/500000)⟩, ⟨45, true, (98321/250000)⟩, ⟨358, true, (19779/200000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 30, 31, 32, 40, 43, 56, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [28, 55, 26, 59, 45], ⟨457, true, (93043/1000000)⟩⟩, ⟨.polynomial 51, [27, 30, 19, 56, 46], ⟨578, true, (57827/500000)⟩⟩, ⟨.polynomial 58, [17, 56, 25, 60, 46], ⟨146, true, (158463/1000000)⟩⟩, ⟨.polynomial 5, [19, 51, 71, 59, 42], ⟨139, true, (6561/50000)⟩⟩, ⟨.polynomial 8, [4, 55, 22, 61, 45], ⟨358, true, (99179/1000000)⟩⟩, ⟨.polynomial 9, [59, 18, 32, 22, 1, 75, 47], ⟨369, true, (58857/500000)⟩⟩, ⟨.polynomial 52, [65, 28, 34, 26, 25, 70, 52], ⟨257, true, (172561/1000000)⟩⟩, ⟨.polynomial 12, [63, 67, 61, 16, 13, 68, 41], ⟨156, true, (30743/200000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (30743/200000)⟩, ⟨257, true, (172561/1000000)⟩, ⟨369, true, (58857/500000)⟩, ⟨358, true, (99179/1000000)⟩, ⟨139, true, (6561/50000)⟩, ⟨146, true, (158463/1000000)⟩, ⟨578, true, (57827/500000)⟩, ⟨457, true, (93043/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [33, 3, 55, 27, 9, 63, 39], ⟨78, true, (469/3125)⟩⟩, ⟨.polynomial 14, [74, 64, 17, 68, 73, 65, 45], ⟨147, true, (188373/1000000)⟩⟩, ⟨.polynomial 15, [74, 15, 17, 69, 21, 65, 46], ⟨479, true, (153853/1000000)⟩⟩, ⟨.polynomial 17, [39, 65, 80, 69, 81, 67, 55], ⟨456, true, (41809/200000)⟩⟩, ⟨.polynomial 53, [40, 65, 63, 33, 26, 67, 50], ⟨347, true, (107057/1000000)⟩⟩, ⟨.polynomial 21, [86, 17, 23, 83, 16, 1, 51], ⟨246, true, (21097/125000)⟩⟩, ⟨.polynomial 22, [88, 13, 33, 78, 87, 1, 50], ⟨47, true, (13921/100000)⟩⟩, ⟨.polynomial 23, [34, 62, 10, 40, 15, 39, 53], ⟨367, true, (20963/200000)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (20963/200000)⟩, ⟨47, true, (13921/100000)⟩, ⟨246, true, (21097/125000)⟩, ⟨347, true, (107057/1000000)⟩, ⟨456, true, (41809/200000)⟩, ⟨479, true, (153853/1000000)⟩, ⟨147, true, (188373/1000000)⟩, ⟨78, true, (469/3125)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [90, 14, 28, 7, 89, 69, 61], ⟨278, true, (22359/200000)⟩⟩, ⟨.polynomial 25, [38, 2, 4], ⟨34, true, (449767/1000000)⟩⟩, ⟨.polynomial 26, [20, 41, 72], ⟨13, true, (193081/500000)⟩⟩, ⟨.polynomial 27, [89, 88, 7], ⟨45, true, (79009/200000)⟩⟩, ⟨.polynomial 59, [90, 43, 17], ⟨14, true, (75921/200000)⟩⟩, ⟨.polynomial 55, [41, 85, 8], ⟨234, true, (353049/1000000)⟩⟩, ⟨.polynomial 30, [42, 15, 77], ⟨235, true, (418553/1000000)⟩⟩, ⟨.polynomial 33, [10, 75, 12], ⟨349, true, (35391/100000)⟩⟩]
def state20 : List Endpoint := [⟨349, true, (35391/100000)⟩, ⟨235, true, (418553/1000000)⟩, ⟨234, true, (353049/1000000)⟩, ⟨14, true, (75921/200000)⟩, ⟨45, true, (79009/200000)⟩, ⟨13, true, (193081/500000)⟩, ⟨34, true, (449767/1000000)⟩, ⟨278, true, (22359/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [79, 8, 48], ⟨356, true, (43879/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 0, 94, 27, 93, 21, 73], ⟨169, true, (19411/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [71, 81, 52, 47, 6, 85], ⟨457, true, (9323/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [72, 82, 53, 48, 45, 22], ⟨578, true, (28943/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 83, 54, 49, 96, 24, 76], ⟨179, true, (108879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [73, 83, 52, 31, 8, 87], ⟨146, true, (159009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [74, 84, 53, 32, 43, 6, 79], ⟨469, true, (36291/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [74, 19, 100, 101, 13, 50], ⟨36, true, (166073/1000000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (166073/1000000)⟩, ⟨469, true, (36291/200000)⟩, ⟨146, true, (159009/1000000)⟩, ⟨179, true, (108879/1000000)⟩, ⟨578, true, (28943/250000)⟩, ⟨457, true, (9323/100000)⟩, ⟨169, true, (19411/200000)⟩, ⟨356, true, (43879/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [75, 20, 101, 102, 106, 10, 9], ⟨236, true, (35329/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [73, 2, 100, 103, 55, 97, 40], ⟨267, true, (32211/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [71, 21, 98, 54, 107, 53, 14], ⟨57, true, (91761/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [72, 22, 99, 55, 106, 3, 105], ⟨67, true, (1614/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [73, 23, 100, 56, 99, 11, 24], ⟨567, true, (156259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [74, 24, 101, 57, 46, 42, 87], ⟨579, true, (17091/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [73, 92, 100, 5, 47, 43, 86], ⟨569, true, (16547/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 93, 101, 6, 46, 91, 10], ⟨679, true, (66693/500000)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (66693/500000)⟩, ⟨569, true, (16547/100000)⟩, ⟨579, true, (17091/100000)⟩, ⟨567, true, (156259/1000000)⟩, ⟨67, true, (1614/15625)⟩, ⟨57, true, (91761/250000)⟩, ⟨267, true, (32211/250000)⟩, ⟨236, true, (35329/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨679, true, (66693/500000)⟩, ⟨569, true, (16547/100000)⟩, ⟨579, true, (17091/100000)⟩, ⟨567, true, (156259/1000000)⟩, ⟨67, true, (1614/15625)⟩, ⟨57, true, (91761/250000)⟩, ⟨267, true, (32211/250000)⟩, ⟨236, true, (35329/200000)⟩, ⟨36, true, (166073/1000000)⟩, ⟨469, true, (36291/200000)⟩, ⟨146, true, (159009/1000000)⟩, ⟨578, true, (28943/250000)⟩, ⟨457, true, (9323/100000)⟩, ⟨169, true, (19411/200000)⟩, ⟨235, true, (418553/1000000)⟩, ⟨45, true, (79009/200000)⟩, ⟨13, true, (193081/500000)⟩, ⟨278, true, (22359/200000)⟩, ⟨367, true, (20963/200000)⟩, ⟨47, true, (13921/100000)⟩, ⟨246, true, (21097/125000)⟩, ⟨347, true, (107057/1000000)⟩, ⟨479, true, (153853/1000000)⟩, ⟨147, true, (188373/1000000)⟩, ⟨78, true, (469/3125)⟩, ⟨156, true, (30743/200000)⟩, ⟨257, true, (172561/1000000)⟩, ⟨369, true, (58857/500000)⟩, ⟨358, true, (99179/1000000)⟩, ⟨38, true, (20053/200000)⟩, ⟨468, true, (32387/100000)⟩, ⟨35, true, (712921/1000000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 40, 44, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [36, 27, 62, 7, 74, 16, 70], ⟨16, true, (129207/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [36, 26, 65, 66, 67, 13, 24], ⟨467, true, (103789/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 24, 56, 23, 58, 12, 15], ⟨167, true, (25257/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [36, 6, 21, 60, 79, 78, 76], ⟨27, true, (1563/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [37, 7, 22, 61, 63, 57, 34], ⟨478, true, (128287/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [37, 54, 16, 8, 36, 13, 34], ⟨37, true, (25709/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [38, 55, 17, 9, 20, 13, 74], ⟨237, true, (79103/500000)⟩⟩, ⟨.polynomial 36, [11, 25], ⟨35, true, (714961/1000000)⟩⟩]
def state23 : List Endpoint := [⟨35, true, (714961/1000000)⟩, ⟨237, true, (79103/500000)⟩, ⟨37, true, (25709/125000)⟩, ⟨478, true, (128287/1000000)⟩, ⟨27, true, (1563/12500)⟩, ⟨167, true, (25257/250000)⟩, ⟨467, true, (103789/1000000)⟩, ⟨16, true, (129207/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 37, [12, 57], ⟨58, true, (351573/500000)⟩⟩, ⟨.polynomial 38, [3, 28, 30], ⟨34, true, (451939/1000000)⟩⟩, ⟨.polynomial 39, [18, 9, 66], ⟨13, true, (9707/25000)⟩⟩, ⟨.polynomial 40, [30, 35, 6], ⟨48, true, (417577/1000000)⟩⟩, ⟨.polynomial 41, [84, 81, 21], ⟨49, true, (73491/200000)⟩⟩, ⟨.polynomial 42, [6, 39, 70], ⟨235, true, (423767/1000000)⟩⟩, ⟨.polynomial 43, [34, 76, 23], ⟨249, true, (443231/1000000)⟩⟩, ⟨.polynomial 44, [41, 32, 26], ⟨258, true, (6252/15625)⟩⟩]
def state24 : List Endpoint := [⟨258, true, (6252/15625)⟩, ⟨249, true, (443231/1000000)⟩, ⟨235, true, (423767/1000000)⟩, ⟨49, true, (73491/200000)⟩, ⟨48, true, (417577/1000000)⟩, ⟨13, true, (9707/25000)⟩, ⟨34, true, (451939/1000000)⟩, ⟨58, true, (351573/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [81, 78, 17], ⟨259, true, (35147/100000)⟩⟩, ⟨.polynomial 46, [81, 23, 14], ⟨127, true, (40359/125000)⟩⟩, ⟨.polynomial 47, [24, 80, 18], ⟨279, true, (35523/100000)⟩⟩, ⟨.polynomial 60, [40, 37, 17], ⟨346, true, (315661/1000000)⟩⟩, ⟨.polynomial 48, [77, 38, 23], ⟨356, true, (177037/500000)⟩⟩, ⟨.polynomial 49, [78, 75, 23], ⟨359, true, (35691/100000)⟩⟩, ⟨.polynomial 50, [20, 17, 71], ⟨468, true, (81269/250000)⟩⟩, ⟨.polynomial 1, [99, 14, 98, 52, 70], ⟨28, true, (53261/500000)⟩⟩]
def state25 : List Endpoint := [⟨28, true, (53261/500000)⟩, ⟨468, true, (81269/250000)⟩, ⟨359, true, (35691/100000)⟩, ⟨356, true, (177037/500000)⟩, ⟨346, true, (315661/1000000)⟩, ⟨279, true, (35523/100000)⟩, ⟨127, true, (40359/125000)⟩, ⟨259, true, (35147/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 2, [14, 95, 16, 96, 69], ⟨36, true, (6667/40000)⟩⟩, ⟨.polynomial 3, [97, 16, 13, 96, 70], ⟨68, true, (160079/1000000)⟩⟩, ⟨.polynomial 4, [102, 54, 18, 94, 64], ⟨38, true, (12569/125000)⟩⟩, ⟨.polynomial 57, [42, 84, 32, 88, 74], ⟨457, true, (18727/200000)⟩⟩, ⟨.polynomial 51, [33, 56, 19, 85, 75], ⟨578, true, (116139/1000000)⟩⟩, ⟨.polynomial 5, [18, 79, 99, 87, 70], ⟨139, true, (131759/1000000)⟩⟩, ⟨.polynomial 8, [3, 83, 21, 89, 73], ⟨358, true, (99263/1000000)⟩⟩, ⟨.polynomial 9, [87, 18, 44, 21, 1, 103, 75], ⟨369, true, (29977/250000)⟩⟩]
def state26 : List Endpoint := [⟨369, true, (29977/250000)⟩, ⟨358, true, (99263/1000000)⟩, ⟨139, true, (131759/1000000)⟩, ⟨578, true, (116139/1000000)⟩, ⟨457, true, (18727/200000)⟩, ⟨38, true, (12569/125000)⟩, ⟨68, true, (160079/1000000)⟩, ⟨36, true, (6667/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨369, true, (29977/250000)⟩, ⟨358, true, (99263/1000000)⟩, ⟨139, true, (131759/1000000)⟩, ⟨578, true, (116139/1000000)⟩, ⟨457, true, (18727/200000)⟩, ⟨38, true, (12569/125000)⟩, ⟨68, true, (160079/1000000)⟩, ⟨36, true, (6667/40000)⟩, ⟨28, true, (53261/500000)⟩, ⟨468, true, (81269/250000)⟩, ⟨359, true, (35691/100000)⟩, ⟨356, true, (177037/500000)⟩, ⟨346, true, (315661/1000000)⟩, ⟨279, true, (35523/100000)⟩, ⟨127, true, (40359/125000)⟩, ⟨259, true, (35147/100000)⟩, ⟨258, true, (6252/15625)⟩, ⟨249, true, (443231/1000000)⟩, ⟨235, true, (423767/1000000)⟩, ⟨49, true, (73491/200000)⟩, ⟨48, true, (417577/1000000)⟩, ⟨58, true, (351573/500000)⟩, ⟨35, true, (714961/1000000)⟩, ⟨237, true, (79103/500000)⟩, ⟨37, true, (25709/125000)⟩, ⟨27, true, (1563/12500)⟩, ⟨16, true, (129207/1000000)⟩, ⟨567, true, (156259/1000000)⟩, ⟨67, true, (1614/15625)⟩, ⟨57, true, (91761/250000)⟩, ⟨45, true, (79009/200000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 31, 35, 36, 37, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [60, 25, 30, 23, 22, 65, 47], ⟨257, true, (175701/1000000)⟩⟩, ⟨.polynomial 61, [60, 62, 56, 18, 13, 63, 36], ⟨146, true, (160851/1000000)⟩⟩, ⟨.polynomial 12, [59, 63, 57, 17, 13, 64, 37], ⟨156, true, (15467/100000)⟩⟩, ⟨.polynomial 13, [31, 4, 51, 25, 9, 59, 35], ⟨78, true, (37649/250000)⟩⟩, ⟨.polynomial 14, [70, 60, 18, 64, 69, 61, 41], ⟨147, true, (37773/200000)⟩⟩, ⟨.polynomial 15, [70, 15, 18, 65, 22, 61, 42], ⟨479, true, (157089/1000000)⟩⟩, ⟨.polynomial 17, [36, 61, 76, 65, 77, 63, 51], ⟨456, true, (209293/1000000)⟩⟩, ⟨.polynomial 53, [37, 61, 59, 31, 27, 63, 46], ⟨347, true, (21609/200000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (21609/200000)⟩, ⟨456, true, (209293/1000000)⟩, ⟨479, true, (157089/1000000)⟩, ⟨147, true, (37773/200000)⟩, ⟨78, true, (37649/250000)⟩, ⟨156, true, (15467/100000)⟩, ⟨146, true, (160851/1000000)⟩, ⟨257, true, (175701/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 21, [82, 17, 24, 79, 16, 1, 47], ⟨246, true, (171367/1000000)⟩⟩, ⟨.polynomial 22, [84, 13, 31, 74, 83, 1, 46], ⟨47, true, (139901/1000000)⟩⟩, ⟨.polynomial 23, [32, 58, 11, 38, 15, 37, 49], ⟨367, true, (21097/200000)⟩⟩, ⟨.polynomial 54, [86, 14, 29, 7, 85, 65, 57], ⟨278, true, (7171/62500)⟩⟩, ⟨.polynomial 25, [36, 2, 4], ⟨34, true, (226809/500000)⟩⟩, ⟨.polynomial 26, [20, 39, 68], ⟨13, true, (194441/500000)⟩⟩, ⟨.polynomial 27, [85, 84, 7], ⟨45, true, (395293/1000000)⟩⟩, ⟨.polynomial 55, [38, 80, 7], ⟨234, true, (359251/1000000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (359251/1000000)⟩, ⟨45, true, (395293/1000000)⟩, ⟨13, true, (194441/500000)⟩, ⟨34, true, (226809/500000)⟩, ⟨278, true, (7171/62500)⟩, ⟨367, true, (21097/200000)⟩, ⟨47, true, (139901/1000000)⟩, ⟨246, true, (171367/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [39, 15, 72], ⟨235, true, (426907/1000000)⟩⟩, ⟨.polynomial 33, [9, 70, 11], ⟨349, true, (179067/500000)⟩⟩, ⟨.polynomial 34, [74, 7, 45], ⟨356, true, (44343/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 0, 89, 26, 88, 21, 68], ⟨169, true, (12139/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [66, 76, 49, 44, 5, 80], ⟨457, true, (46831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [67, 77, 50, 45, 42, 22], ⟨578, true, (58087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 78, 51, 46, 91, 24, 71], ⟨179, true, (10923/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [68, 78, 49, 30, 42, 5, 73], ⟨469, true, (183579/1000000)⟩⟩]
def state29 : List Endpoint := [⟨469, true, (183579/1000000)⟩, ⟨179, true, (10923/100000)⟩, ⟨578, true, (58087/500000)⟩, ⟨457, true, (46831/500000)⟩, ⟨169, true, (12139/125000)⟩, ⟨356, true, (44343/125000)⟩, ⟨349, true, (179067/500000)⟩, ⟨235, true, (426907/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 17, 94, 95, 11, 46], ⟨36, true, (33383/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [69, 18, 95, 96, 100, 9, 8], ⟨236, true, (44681/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [67, 2, 94, 97, 51, 91, 39], ⟨267, true, (12969/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 19, 92, 50, 101, 49, 12], ⟨57, true, (92077/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [66, 20, 93, 51, 100, 3, 99], ⟨67, true, (20683/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [67, 21, 94, 52, 93, 10, 22], ⟨567, true, (157759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [68, 22, 95, 53, 45, 40, 81], ⟨579, true, (172501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 86, 94, 5, 46, 41, 80], ⟨569, true, (166609/1000000)⟩⟩]
def state30 : List Endpoint := [⟨569, true, (166609/1000000)⟩, ⟨579, true, (172501/1000000)⟩, ⟨567, true, (157759/1000000)⟩, ⟨67, true, (20683/200000)⟩, ⟨57, true, (92077/250000)⟩, ⟨267, true, (12969/100000)⟩, ⟨236, true, (44681/250000)⟩, ⟨36, true, (33383/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 87, 95, 6, 45, 85, 9], ⟨679, true, (67173/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [68, 33, 94, 7, 106, 19, 102], ⟨16, true, (129543/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [68, 31, 97, 98, 99, 13, 29], ⟨467, true, (51947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 29, 88, 27, 90, 33, 15], ⟨167, true, (101249/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [68, 6, 25, 92, 111, 110, 108], ⟨27, true, (25049/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [69, 7, 26, 93, 95, 89, 46], ⟨478, true, (128471/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [69, 86, 16, 8, 60, 13, 43], ⟨37, true, (206373/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [70, 87, 17, 9, 22, 13, 106], ⟨237, true, (159923/1000000)⟩⟩]
def state31 : List Endpoint := [⟨237, true, (159923/1000000)⟩, ⟨37, true, (206373/1000000)⟩, ⟨478, true, (128471/1000000)⟩, ⟨27, true, (25049/200000)⟩, ⟨167, true, (101249/1000000)⟩, ⟨467, true, (51947/500000)⟩, ⟨16, true, (129543/1000000)⟩, ⟨679, true, (67173/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨237, true, (159923/1000000)⟩, ⟨37, true, (206373/1000000)⟩, ⟨478, true, (128471/1000000)⟩, ⟨27, true, (25049/200000)⟩, ⟨167, true, (101249/1000000)⟩, ⟨467, true, (51947/500000)⟩, ⟨16, true, (129543/1000000)⟩, ⟨679, true, (67173/500000)⟩, ⟨569, true, (166609/1000000)⟩, ⟨579, true, (172501/1000000)⟩, ⟨567, true, (157759/1000000)⟩, ⟨67, true, (20683/200000)⟩, ⟨57, true, (92077/250000)⟩, ⟨267, true, (12969/100000)⟩, ⟨36, true, (33383/200000)⟩, ⟨469, true, (183579/1000000)⟩, ⟨578, true, (58087/500000)⟩, ⟨169, true, (12139/125000)⟩, ⟨45, true, (395293/1000000)⟩, ⟨278, true, (7171/62500)⟩, ⟨367, true, (21097/200000)⟩, ⟨47, true, (139901/1000000)⟩, ⟨246, true, (171367/1000000)⟩, ⟨347, true, (21609/200000)⟩, ⟨78, true, (37649/250000)⟩, ⟨257, true, (175701/1000000)⟩, ⟨358, true, (99263/1000000)⟩, ⟨38, true, (12569/125000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 25, 28, 29, 30, 31, 32, 36, 39, 41, 45, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 36, [11, 20], ⟨35, true, (2863/4000)⟩⟩, ⟨.polynomial 37, [12, 46], ⟨58, true, (140653/200000)⟩⟩, ⟨.polynomial 38, [3, 23, 25], ⟨34, true, (454319/1000000)⟩⟩, ⟨.polynomial 39, [17, 9, 55], ⟨13, true, (194729/500000)⟩⟩, ⟨.polynomial 40, [25, 28, 6], ⟨48, true, (52371/125000)⟩⟩, ⟨.polynomial 41, [73, 70, 20], ⟨49, true, (369579/1000000)⟩⟩, ⟨.polynomial 42, [6, 31, 59], ⟨235, true, (26789/62500)⟩⟩, ⟨.polynomial 43, [29, 65, 22], ⟨249, true, (223973/500000)⟩⟩]
def state32 : List Endpoint := [⟨249, true, (223973/500000)⟩, ⟨235, true, (26789/62500)⟩, ⟨49, true, (369579/1000000)⟩, ⟨48, true, (52371/125000)⟩, ⟨13, true, (194729/500000)⟩, ⟨34, true, (454319/1000000)⟩, ⟨58, true, (140653/200000)⟩, ⟨35, true, (2863/4000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [33, 27, 24], ⟨258, true, (406611/1000000)⟩⟩, ⟨.polynomial 45, [70, 67, 17], ⟨259, true, (352609/1000000)⟩⟩, ⟨.polynomial 46, [70, 23, 14], ⟨127, true, (323939/1000000)⟩⟩, ⟨.polynomial 47, [24, 69, 18], ⟨279, true, (89259/250000)⟩⟩, ⟨.polynomial 60, [35, 32, 17], ⟨346, true, (19839/62500)⟩⟩, ⟨.polynomial 48, [66, 33, 23], ⟨356, true, (89061/250000)⟩⟩, ⟨.polynomial 49, [67, 64, 23], ⟨359, true, (358501/1000000)⟩⟩, ⟨.polynomial 50, [20, 17, 60], ⟨468, true, (65073/200000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (65073/200000)⟩, ⟨359, true, (358501/1000000)⟩, ⟨356, true, (89061/250000)⟩, ⟨346, true, (19839/62500)⟩, ⟨279, true, (89259/250000)⟩, ⟨127, true, (323939/1000000)⟩, ⟨259, true, (352609/1000000)⟩, ⟨258, true, (406611/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 1, [88, 14, 87, 43, 59], ⟨28, true, (53313/500000)⟩⟩, ⟨.polynomial 2, [14, 84, 16, 85, 58], ⟨36, true, (20891/125000)⟩⟩, ⟨.polynomial 3, [86, 16, 13, 85, 59], ⟨68, true, (32059/200000)⟩⟩, ⟨.polynomial 4, [91, 45, 18, 83, 53], ⟨38, true, (5033/50000)⟩⟩, ⟨.polynomial 57, [38, 73, 32, 77, 63], ⟨457, true, (1173/12500)⟩⟩, ⟨.polynomial 51, [33, 47, 19, 74, 64], ⟨578, true, (11633/100000)⟩⟩, ⟨.polynomial 5, [18, 68, 88, 76, 59], ⟨139, true, (5277/40000)⟩⟩, ⟨.polynomial 8, [3, 72, 21, 78, 62], ⟨358, true, (99291/1000000)⟩⟩]
def state34 : List Endpoint := [⟨358, true, (99291/1000000)⟩, ⟨139, true, (5277/40000)⟩, ⟨578, true, (11633/100000)⟩, ⟨457, true, (1173/12500)⟩, ⟨38, true, (5033/50000)⟩, ⟨68, true, (32059/200000)⟩, ⟨36, true, (20891/125000)⟩, ⟨28, true, (53313/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 9, [76, 18, 41, 21, 1, 92, 64], ⟨369, true, (30133/250000)⟩⟩, ⟨.polynomial 52, [82, 28, 43, 25, 24, 87, 69], ⟨257, true, (88347/500000)⟩⟩, ⟨.polynomial 61, [82, 84, 78, 18, 13, 85, 58], ⟨146, true, (161651/1000000)⟩⟩, ⟨.polynomial 12, [81, 85, 79, 17, 13, 86, 59], ⟨156, true, (155079/1000000)⟩⟩, ⟨.polynomial 13, [39, 4, 73, 27, 9, 81, 57], ⟨78, true, (150773/1000000)⟩⟩, ⟨.polynomial 14, [92, 82, 18, 86, 91, 83, 63], ⟨147, true, (2363/12500)⟩⟩, ⟨.polynomial 15, [92, 15, 18, 87, 22, 83, 64], ⟨479, true, (39541/250000)⟩⟩, ⟨.polynomial 17, [49, 83, 98, 87, 99, 85, 73], ⟨456, true, (13083/62500)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (13083/62500)⟩, ⟨479, true, (39541/250000)⟩, ⟨147, true, (2363/12500)⟩, ⟨78, true, (150773/1000000)⟩, ⟨156, true, (155079/1000000)⟩, ⟨146, true, (161651/1000000)⟩, ⟨257, true, (88347/500000)⟩, ⟨369, true, (30133/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 53, [50, 83, 81, 33, 27, 85, 68], ⟨347, true, (108293/1000000)⟩⟩, ⟨.polynomial 21, [104, 17, 24, 101, 16, 1, 69], ⟨246, true, (10761/62500)⟩⟩, ⟨.polynomial 22, [106, 13, 33, 96, 105, 1, 68], ⟨47, true, (28023/200000)⟩⟩, ⟨.polynomial 23, [34, 80, 11, 46, 15, 45, 71], ⟨367, true, (105777/1000000)⟩⟩, ⟨.polynomial 54, [108, 14, 29, 7, 107, 87, 79], ⟨278, true, (115677/1000000)⟩⟩, ⟨.polynomial 25, [38, 2, 4], ⟨34, true, (454781/1000000)⟩⟩, ⟨.polynomial 26, [20, 44, 90], ⟨13, true, (389671/1000000)⟩⟩, ⟨.polynomial 27, [107, 106, 7], ⟨45, true, (6177/15625)⟩⟩]
def state36 : List Endpoint := [⟨45, true, (6177/15625)⟩, ⟨13, true, (389671/1000000)⟩, ⟨34, true, (454781/1000000)⟩, ⟨278, true, (115677/1000000)⟩, ⟨367, true, (105777/1000000)⟩, ⟨47, true, (28023/200000)⟩, ⟨246, true, (10761/62500)⟩, ⟨347, true, (108293/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨45, true, (6177/15625)⟩, ⟨13, true, (389671/1000000)⟩, ⟨34, true, (454781/1000000)⟩, ⟨278, true, (115677/1000000)⟩, ⟨367, true, (105777/1000000)⟩, ⟨47, true, (28023/200000)⟩, ⟨246, true, (10761/62500)⟩, ⟨347, true, (108293/1000000)⟩, ⟨456, true, (13083/62500)⟩, ⟨479, true, (39541/250000)⟩, ⟨147, true, (2363/12500)⟩, ⟨78, true, (150773/1000000)⟩, ⟨156, true, (155079/1000000)⟩, ⟨146, true, (161651/1000000)⟩, ⟨257, true, (88347/500000)⟩, ⟨369, true, (30133/250000)⟩, ⟨358, true, (99291/1000000)⟩, ⟨139, true, (5277/40000)⟩, ⟨38, true, (5033/50000)⟩, ⟨36, true, (20891/125000)⟩, ⟨468, true, (65073/200000)⟩, ⟨359, true, (358501/1000000)⟩, ⟨279, true, (89259/250000)⟩, ⟨259, true, (352609/1000000)⟩, ⟨49, true, (369579/1000000)⟩, ⟨58, true, (140653/200000)⟩, ⟨35, true, (2863/4000)⟩, ⟨237, true, (159923/1000000)⟩, ⟨37, true, (206373/1000000)⟩, ⟨27, true, (25049/200000)⟩, ⟨16, true, (129543/1000000)⟩, ⟨567, true, (157759/1000000)⟩, ⟨57, true, (92077/250000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 25, 28, 30, 34, 38, 39, 40, 41, 43, 46, 50, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [27, 67, 7], ⟨234, true, (5644/15625)⟩⟩, ⟨.polynomial 30, [28, 15, 59], ⟨235, true, (429617/1000000)⟩⟩, ⟨.polynomial 33, [9, 57, 11], ⟨349, true, (359457/1000000)⟩⟩, ⟨.polynomial 34, [61, 7, 34], ⟨356, true, (44567/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 0, 76, 23, 75, 21, 55], ⟨169, true, (9713/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [53, 63, 37, 33, 5, 67], ⟨457, true, (23461/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [54, 64, 38, 34, 31, 22], ⟨578, true, (58171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 65, 39, 35, 78, 24, 58], ⟨179, true, (27339/250000)⟩⟩]
def state37 : List Endpoint := [⟨179, true, (27339/250000)⟩, ⟨578, true, (58171/500000)⟩, ⟨457, true, (23461/250000)⟩, ⟨169, true, (9713/100000)⟩, ⟨356, true, (44567/125000)⟩, ⟨349, true, (359457/1000000)⟩, ⟨235, true, (429617/1000000)⟩, ⟨234, true, (5644/15625)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [55, 65, 38, 27, 32, 5, 60], ⟨469, true, (184273/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [55, 17, 81, 82, 11, 35], ⟨36, true, (83597/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [56, 18, 82, 83, 87, 9, 8], ⟨236, true, (2803/15625)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [54, 2, 81, 84, 40, 78, 33], ⟨267, true, (64983/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [52, 19, 79, 39, 88, 38, 12], ⟨57, true, (36873/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [53, 20, 80, 40, 87, 3, 86], ⟨67, true, (51727/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [54, 21, 81, 41, 80, 10, 22], ⟨567, true, (79161/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [55, 22, 82, 42, 38, 36, 68], ⟨579, true, (173009/1000000)⟩⟩]
def state38 : List Endpoint := [⟨579, true, (173009/1000000)⟩, ⟨567, true, (79161/500000)⟩, ⟨67, true, (51727/500000)⟩, ⟨57, true, (36873/100000)⟩, ⟨267, true, (64983/500000)⟩, ⟨236, true, (2803/15625)⟩, ⟨36, true, (83597/500000)⟩, ⟨469, true, (184273/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 73, 81, 5, 39, 37, 67], ⟨569, true, (166993/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 74, 82, 6, 39, 72, 9], ⟨679, true, (134651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 33, 81, 7, 93, 19, 89], ⟨16, true, (129641/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [55, 31, 84, 85, 86, 13, 29], ⟨467, true, (51967/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 29, 75, 27, 77, 33, 15], ⟨167, true, (3167/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [55, 6, 25, 79, 98, 97, 95], ⟨27, true, (62667/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [56, 7, 26, 80, 82, 76, 42], ⟨478, true, (25703/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [56, 73, 16, 8, 49, 13, 41], ⟨37, true, (41327/200000)⟩⟩]
def state39 : List Endpoint := [⟨37, true, (41327/200000)⟩, ⟨478, true, (25703/200000)⟩, ⟨27, true, (62667/500000)⟩, ⟨167, true, (3167/31250)⟩, ⟨467, true, (51967/500000)⟩, ⟨16, true, (129641/1000000)⟩, ⟨679, true, (134651/1000000)⟩, ⟨569, true, (166993/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [57, 74, 17, 9, 22, 13, 93], ⟨237, true, (32097/200000)⟩⟩, ⟨.polynomial 36, [11, 29], ⟨35, true, (716081/1000000)⟩⟩, ⟨.polynomial 37, [12, 76], ⟨58, true, (87913/125000)⟩⟩, ⟨.polynomial 38, [3, 32, 34], ⟨34, true, (455043/1000000)⟩⟩, ⟨.polynomial 62, [76, 15, 86], ⟨37, false, (82953/200000)⟩⟩, ⟨.polynomial 39, [19, 10, 86], ⟨13, true, (77967/200000)⟩⟩, ⟨.polynomial 40, [35, 41, 7], ⟨48, true, (419403/1000000)⟩⟩, ⟨.polynomial 41, [104, 101, 22], ⟨49, true, (370273/1000000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (370273/1000000)⟩, ⟨48, true, (419403/1000000)⟩, ⟨13, true, (77967/200000)⟩, ⟨37, false, (82953/200000)⟩, ⟨34, true, (455043/1000000)⟩, ⟨58, true, (87913/125000)⟩, ⟨35, true, (716081/1000000)⟩, ⟨237, true, (32097/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨49, true, (370273/1000000)⟩, ⟨48, true, (419403/1000000)⟩, ⟨13, true, (77967/200000)⟩, ⟨37, false, (82953/200000)⟩, ⟨34, true, (455043/1000000)⟩, ⟨58, true, (87913/125000)⟩, ⟨35, true, (716081/1000000)⟩, ⟨237, true, (32097/200000)⟩, ⟨37, true, (41327/200000)⟩, ⟨478, true, (25703/200000)⟩, ⟨27, true, (62667/500000)⟩, ⟨167, true, (3167/31250)⟩, ⟨467, true, (51967/500000)⟩, ⟨16, true, (129641/1000000)⟩, ⟨679, true, (134651/1000000)⟩, ⟨569, true, (166993/1000000)⟩, ⟨579, true, (173009/1000000)⟩, ⟨567, true, (79161/500000)⟩, ⟨67, true, (51727/500000)⟩, ⟨57, true, (36873/100000)⟩, ⟨267, true, (64983/500000)⟩, ⟨469, true, (184273/1000000)⟩, ⟨578, true, (58171/500000)⟩, ⟨169, true, (9713/100000)⟩, ⟨45, true, (6177/15625)⟩, ⟨278, true, (115677/1000000)⟩, ⟨367, true, (105777/1000000)⟩, ⟨246, true, (10761/62500)⟩, ⟨347, true, (108293/1000000)⟩, ⟨78, true, (150773/1000000)⟩, ⟨257, true, (88347/500000)⟩, ⟨358, true, (99291/1000000)⟩, ⟨38, true, (5033/50000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 27, 32, 35, 36, 38, 39, 43, 46, 48, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 42, [7, 30, 58], ⟨235, true, (430179/1000000)⟩⟩, ⟨.polynomial 43, [28, 64, 22], ⟨249, true, (449449/1000000)⟩⟩, ⟨.polynomial 44, [32, 27, 24], ⟨258, true, (408713/1000000)⟩⟩, ⟨.polynomial 45, [69, 66, 18], ⟨259, true, (352993/1000000)⟩⟩, ⟨.polynomial 46, [69, 24, 15], ⟨127, true, (32431/100000)⟩⟩, ⟨.polynomial 47, [25, 68, 19], ⟨279, true, (357617/1000000)⟩⟩, ⟨.polynomial 60, [34, 32, 18], ⟨346, true, (79501/250000)⟩⟩, ⟨.polynomial 48, [65, 33, 24], ⟨356, true, (357099/1000000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (357099/1000000)⟩, ⟨346, true, (79501/250000)⟩, ⟨279, true, (357617/1000000)⟩, ⟨127, true, (32431/100000)⟩, ⟨259, true, (352993/1000000)⟩, ⟨258, true, (408713/1000000)⟩, ⟨249, true, (449449/1000000)⟩, ⟨235, true, (430179/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 49, [66, 63, 24], ⟨359, true, (359009/1000000)⟩⟩, ⟨.polynomial 50, [21, 18, 59], ⟨468, true, (325449/1000000)⟩⟩, ⟨.polynomial 1, [87, 15, 86, 42, 58], ⟨28, true, (21333/200000)⟩⟩, ⟨.polynomial 2, [15, 83, 17, 84, 57], ⟨36, true, (83639/500000)⟩⟩, ⟨.polynomial 3, [85, 17, 13, 84, 58], ⟨68, true, (160363/1000000)⟩⟩, ⟨.polynomial 4, [90, 44, 19, 82, 52], ⟨38, true, (3147/31250)⟩⟩, ⟨.polynomial 57, [38, 72, 33, 76, 62], ⟨457, true, (93903/1000000)⟩⟩, ⟨.polynomial 5, [17, 66, 86, 74, 57], ⟨139, true, (65989/500000)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (65989/500000)⟩, ⟨457, true, (93903/1000000)⟩, ⟨38, true, (3147/31250)⟩, ⟨68, true, (160363/1000000)⟩, ⟨36, true, (83639/500000)⟩, ⟨28, true, (21333/200000)⟩, ⟨468, true, (325449/1000000)⟩, ⟨359, true, (359009/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [35, 72, 45, 74, 19], ⟨578, true, (29121/250000)⟩⟩, ⟨.polynomial 8, [3, 71, 22, 77, 61], ⟨358, true, (99301/1000000)⟩⟩, ⟨.polynomial 9, [75, 18, 41, 22, 2, 91, 63], ⟨369, true, (120729/1000000)⟩⟩, ⟨.polynomial 52, [81, 29, 43, 26, 25, 86, 68], ⟨257, true, (88511/500000)⟩⟩, ⟨.polynomial 61, [81, 83, 77, 18, 13, 84, 57], ⟨146, true, (161909/1000000)⟩⟩, ⟨.polynomial 12, [80, 84, 78, 17, 13, 85, 58], ⟨156, true, (4851/31250)⟩⟩, ⟨.polynomial 13, [40, 4, 72, 28, 9, 80, 56], ⟨78, true, (75421/500000)⟩⟩, ⟨.polynomial 14, [91, 81, 18, 85, 90, 82, 62], ⟨147, true, (189101/1000000)⟩⟩]
def state43 : List Endpoint := [⟨147, true, (189101/1000000)⟩, ⟨78, true, (75421/500000)⟩, ⟨156, true, (4851/31250)⟩, ⟨146, true, (161909/1000000)⟩, ⟨257, true, (88511/500000)⟩, ⟨369, true, (120729/1000000)⟩, ⟨358, true, (99301/1000000)⟩, ⟨578, true, (29121/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 15, [91, 15, 18, 86, 22, 82, 63], ⟨479, true, (158507/1000000)⟩⟩, ⟨.polynomial 17, [49, 82, 97, 86, 98, 84, 72], ⟨456, true, (209333/1000000)⟩⟩, ⟨.polynomial 53, [50, 82, 80, 34, 27, 84, 67], ⟨347, true, (108371/1000000)⟩⟩, ⟨.polynomial 21, [103, 17, 24, 100, 16, 1, 68], ⟨246, true, (34487/200000)⟩⟩, ⟨.polynomial 22, [105, 13, 34, 95, 104, 1, 67], ⟨47, true, (140193/1000000)⟩⟩, ⟨.polynomial 23, [35, 79, 11, 47, 15, 46, 70], ⟨367, true, (10589/100000)⟩⟩, ⟨.polynomial 54, [107, 13, 29, 7, 106, 86, 78], ⟨278, true, (23199/200000)⟩⟩, ⟨.polynomial 25, [39, 2, 4], ⟨34, true, (455199/1000000)⟩⟩]
def state44 : List Endpoint := [⟨34, true, (455199/1000000)⟩, ⟨278, true, (23199/200000)⟩, ⟨367, true, (10589/100000)⟩, ⟨47, true, (140193/1000000)⟩, ⟨246, true, (34487/200000)⟩, ⟨347, true, (108371/1000000)⟩, ⟨456, true, (209333/1000000)⟩, ⟨479, true, (158507/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨34, true, (455199/1000000)⟩, ⟨278, true, (23199/200000)⟩, ⟨367, true, (10589/100000)⟩, ⟨47, true, (140193/1000000)⟩, ⟨246, true, (34487/200000)⟩, ⟨347, true, (108371/1000000)⟩, ⟨456, true, (209333/1000000)⟩, ⟨479, true, (158507/1000000)⟩, ⟨147, true, (189101/1000000)⟩, ⟨78, true, (75421/500000)⟩, ⟨156, true, (4851/31250)⟩, ⟨146, true, (161909/1000000)⟩, ⟨257, true, (88511/500000)⟩, ⟨369, true, (120729/1000000)⟩, ⟨358, true, (99301/1000000)⟩, ⟨578, true, (29121/250000)⟩, ⟨139, true, (65989/500000)⟩, ⟨38, true, (3147/31250)⟩, ⟨36, true, (83639/500000)⟩, ⟨468, true, (325449/1000000)⟩, ⟨359, true, (359009/1000000)⟩, ⟨279, true, (357617/1000000)⟩, ⟨259, true, (352993/1000000)⟩, ⟨49, true, (370273/1000000)⟩, ⟨35, true, (716081/1000000)⟩, ⟨237, true, (32097/200000)⟩, ⟨37, true, (41327/200000)⟩, ⟨27, true, (62667/500000)⟩, ⟨16, true, (129641/1000000)⟩, ⟨567, true, (79161/500000)⟩, ⟨57, true, (36873/100000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 26, 28, 32, 38, 39, 40, 42, 45, 49, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 26, [18, 28, 55], ⟨13, true, (389919/1000000)⟩⟩, ⟨.polynomial 27, [72, 71, 7], ⟨45, true, (395333/1000000)⟩⟩, ⟨.polynomial 55, [27, 67, 7], ⟨234, true, (5654/15625)⟩⟩, ⟨.polynomial 30, [28, 15, 59], ⟨235, true, (430507/1000000)⟩⟩, ⟨.polynomial 64, [16, 5, 19], ⟨258, true, (409501/1000000)⟩⟩, ⟨.polynomial 33, [10, 58, 12], ⟨349, true, (179939/500000)⟩⟩, ⟨.polynomial 34, [62, 8, 35], ⟨356, true, (89303/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 0, 77, 25, 76, 23, 56], ⟨169, true, (19427/200000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (19427/200000)⟩, ⟨356, true, (89303/250000)⟩, ⟨349, true, (179939/500000)⟩, ⟨258, true, (409501/1000000)⟩, ⟨235, true, (430507/1000000)⟩, ⟨234, true, (5654/15625)⟩, ⟨45, true, (395333/1000000)⟩, ⟨13, true, (389919/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [54, 64, 38, 34, 6, 68], ⟨457, true, (5869/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 65, 39, 35, 78, 25, 58], ⟨179, true, (109397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [55, 65, 38, 28, 33, 4, 60], ⟨469, true, (184493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [55, 17, 81, 82, 11, 35], ⟨36, true, (167301/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [56, 18, 82, 83, 87, 9, 8], ⟨236, true, (17961/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [54, 2, 81, 84, 40, 78, 34], ⟨267, true, (6503/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [52, 19, 79, 39, 88, 38, 12], ⟨57, true, (368877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [53, 20, 80, 40, 87, 3, 86], ⟨67, true, (103469/1000000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (103469/1000000)⟩, ⟨57, true, (368877/1000000)⟩, ⟨267, true, (6503/50000)⟩, ⟨236, true, (17961/100000)⟩, ⟨36, true, (167301/1000000)⟩, ⟨469, true, (184493/1000000)⟩, ⟨179, true, (109397/1000000)⟩, ⟨457, true, (5869/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [54, 21, 81, 41, 80, 9, 22], ⟨567, true, (79259/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [55, 22, 82, 42, 39, 37, 68], ⟨579, true, (86587/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [54, 73, 81, 5, 40, 38, 67], ⟨569, true, (167119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 74, 82, 6, 40, 72, 9], ⟨679, true, (134749/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 33, 81, 7, 93, 19, 89], ⟨16, true, (129671/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [55, 31, 84, 85, 86, 12, 29], ⟨467, true, (25987/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 29, 75, 27, 77, 33, 14], ⟨167, true, (50687/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [55, 6, 25, 79, 98, 97, 95], ⟨27, true, (125369/1000000)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (125369/1000000)⟩, ⟨167, true, (50687/500000)⟩, ⟨467, true, (25987/250000)⟩, ⟨16, true, (129671/1000000)⟩, ⟨679, true, (134749/1000000)⟩, ⟨569, true, (167119/1000000)⟩, ⟨579, true, (86587/500000)⟩, ⟨567, true, (79259/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [56, 7, 26, 80, 82, 76, 43], ⟨478, true, (8033/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [56, 73, 40, 8, 49, 13, 42], ⟨37, true, (827/4000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [57, 74, 41, 9, 22, 13, 93], ⟨237, true, (160681/1000000)⟩⟩, ⟨.polynomial 36, [11, 29], ⟨35, true, (716209/1000000)⟩⟩, ⟨.polynomial 37, [12, 76], ⟨58, true, (703319/1000000)⟩⟩, ⟨.polynomial 38, [3, 32, 34], ⟨34, true, (227657/500000)⟩⟩, ⟨.polynomial 62, [76, 15, 86], ⟨37, false, (207309/500000)⟩⟩, ⟨.polynomial 39, [19, 10, 86], ⟨13, true, (97493/250000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (97493/250000)⟩, ⟨37, false, (207309/500000)⟩, ⟨34, true, (227657/500000)⟩, ⟨58, true, (703319/1000000)⟩, ⟨35, true, (716209/1000000)⟩, ⟨237, true, (160681/1000000)⟩, ⟨37, true, (827/4000)⟩, ⟨478, true, (8033/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨13, true, (97493/250000)⟩, ⟨37, false, (207309/500000)⟩, ⟨34, true, (227657/500000)⟩, ⟨58, true, (703319/1000000)⟩, ⟨35, true, (716209/1000000)⟩, ⟨237, true, (160681/1000000)⟩, ⟨37, true, (827/4000)⟩, ⟨478, true, (8033/62500)⟩, ⟨27, true, (125369/1000000)⟩, ⟨167, true, (50687/500000)⟩, ⟨467, true, (25987/250000)⟩, ⟨16, true, (129671/1000000)⟩, ⟨679, true, (134749/1000000)⟩, ⟨569, true, (167119/1000000)⟩, ⟨579, true, (86587/500000)⟩, ⟨567, true, (79259/500000)⟩, ⟨67, true, (103469/1000000)⟩, ⟨57, true, (368877/1000000)⟩, ⟨267, true, (6503/50000)⟩, ⟨469, true, (184493/1000000)⟩, ⟨169, true, (19427/200000)⟩, ⟨258, true, (409501/1000000)⟩, ⟨45, true, (395333/1000000)⟩, ⟨367, true, (10589/100000)⟩, ⟨47, true, (140193/1000000)⟩, ⟨246, true, (34487/200000)⟩, ⟨347, true, (108371/1000000)⟩, ⟨456, true, (209333/1000000)⟩, ⟨78, true, (75421/500000)⟩, ⟨358, true, (99301/1000000)⟩, ⟨38, true, (3147/31250)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (34102587/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 24, 27, 30, 34, 35, 36, 37, 38, 41, 46, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 40, [24, 28, 7], ⟨48, true, (419563/1000000)⟩⟩, ⟨.polynomial 41, [72, 69, 20], ⟨49, true, (370493/1000000)⟩⟩, ⟨.polynomial 43, [27, 63, 21], ⟨249, true, (56241/125000)⟩⟩, ⟨.polynomial 45, [67, 64, 16], ⟨259, true, (353119/1000000)⟩⟩, ⟨.polynomial 46, [67, 22, 13], ⟨127, true, (162217/500000)⟩⟩, ⟨.polynomial 47, [23, 66, 17], ⟨279, true, (357809/1000000)⟩⟩, ⟨.polynomial 60, [32, 29, 16], ⟨346, true, (318209/1000000)⟩⟩, ⟨.polynomial 48, [63, 30, 22], ⟨356, true, (11169/31250)⟩⟩]
def state49 : List Endpoint := [⟨356, true, (11169/31250)⟩, ⟨346, true, (318209/1000000)⟩, ⟨279, true, (357809/1000000)⟩, ⟨127, true, (162217/500000)⟩, ⟨259, true, (353119/1000000)⟩, ⟨249, true, (56241/125000)⟩, ⟨49, true, (370493/1000000)⟩, ⟨48, true, (419563/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 49, [64, 61, 22], ⟨359, true, (179587/500000)⟩⟩, ⟨.polynomial 50, [19, 16, 57], ⟨468, true, (81369/250000)⟩⟩, ⟨.polynomial 1, [85, 13, 84, 40, 56], ⟨28, true, (2667/25000)⟩⟩, ⟨.polynomial 2, [13, 81, 15, 82, 55], ⟨36, true, (33467/200000)⟩⟩, ⟨.polynomial 3, [83, 15, 11, 82, 56], ⟨68, true, (40097/250000)⟩⟩, ⟨.polynomial 4, [88, 42, 17, 80, 50], ⟨38, true, (100721/1000000)⟩⟩, ⟨.polynomial 57, [36, 70, 31, 74, 60], ⟨457, true, (23481/250000)⟩⟩, ⟨.polynomial 5, [15, 64, 84, 72, 55], ⟨139, true, (131997/1000000)⟩⟩]
def state50 : List Endpoint := [⟨139, true, (131997/1000000)⟩, ⟨457, true, (23481/250000)⟩, ⟨38, true, (100721/1000000)⟩, ⟨68, true, (40097/250000)⟩, ⟨36, true, (33467/200000)⟩, ⟨28, true, (2667/25000)⟩, ⟨468, true, (81369/250000)⟩, ⟨359, true, (179587/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 63, [33, 70, 44, 72, 17], ⟨578, true, (58287/500000)⟩⟩, ⟨.polynomial 8, [3, 69, 20, 75, 59], ⟨358, true, (19861/200000)⟩⟩, ⟨.polynomial 9, [73, 16, 38, 20, 2, 89, 61], ⟨369, true, (30199/250000)⟩⟩, ⟨.polynomial 52, [79, 27, 41, 24, 23, 84, 66], ⟨257, true, (177137/1000000)⟩⟩, ⟨.polynomial 61, [79, 81, 75, 17, 13, 82, 55], ⟨146, true, (161993/1000000)⟩⟩, ⟨.polynomial 12, [78, 82, 76, 17, 13, 83, 56], ⟨156, true, (77643/500000)⟩⟩, ⟨.polynomial 13, [38, 4, 70, 26, 9, 78, 54], ⟨78, true, (150869/1000000)⟩⟩, ⟨.polynomial 14, [89, 79, 18, 83, 88, 80, 60], ⟨147, true, (189121/1000000)⟩⟩]
def state51 : List Endpoint := [⟨147, true, (189121/1000000)⟩, ⟨78, true, (150869/1000000)⟩, ⟨156, true, (77643/500000)⟩, ⟨146, true, (161993/1000000)⟩, ⟨257, true, (177137/1000000)⟩, ⟨369, true, (30199/250000)⟩, ⟨358, true, (19861/200000)⟩, ⟨578, true, (58287/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 15, [89, 15, 18, 84, 21, 80, 61], ⟨479, true, (79309/500000)⟩⟩, ⟨.polynomial 53, [47, 79, 77, 31, 24, 81, 64], ⟨347, true, (108401/1000000)⟩⟩, ⟨.polynomial 21, [100, 16, 47, 97, 15, 53, 65], ⟨246, true, (172531/1000000)⟩⟩, ⟨.polynomial 22, [102, 12, 31, 92, 101, 1, 64], ⟨47, true, (140223/1000000)⟩⟩, ⟨.polynomial 23, [32, 76, 10, 44, 14, 43, 67], ⟨367, true, (105931/1000000)⟩⟩, ⟨.polynomial 25, [35, 1, 3], ⟨34, true, (227687/500000)⟩⟩, ⟨.polynomial 26, [18, 41, 85], ⟨13, true, (195003/500000)⟩⟩, ⟨.polynomial 55, [36, 96, 5], ⟨234, true, (181041/500000)⟩⟩]
def state52 : List Endpoint := [⟨234, true, (181041/500000)⟩, ⟨13, true, (195003/500000)⟩, ⟨34, true, (227687/500000)⟩, ⟨367, true, (105931/1000000)⟩, ⟨47, true, (140223/1000000)⟩, ⟨246, true, (172531/1000000)⟩, ⟨347, true, (108401/1000000)⟩, ⟨479, true, (79309/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 30, [37, 12, 88], ⟨235, true, (215409/500000)⟩⟩, ⟨.polynomial 33, [7, 86, 8], ⟨349, true, (360019/1000000)⟩⟩, ⟨.polynomial 34, [90, 5, 49], ⟨356, true, (357449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 0, 105, 23, 104, 19, 84], ⟨169, true, (97137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 92, 53, 42, 105, 20, 85], ⟨179, true, (27353/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [82, 92, 48, 25, 35, 3, 87], ⟨469, true, (46141/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [82, 65, 108, 109, 8, 42], ⟨36, true, (10459/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [83, 66, 109, 110, 114, 7, 6], ⟨236, true, (179687/1000000)⟩⟩]
def state53 : List Endpoint := [⟨236, true, (179687/1000000)⟩, ⟨36, true, (10459/62500)⟩, ⟨469, true, (46141/250000)⟩, ⟨179, true, (27353/250000)⟩, ⟨169, true, (97137/1000000)⟩, ⟨356, true, (357449/1000000)⟩, ⟨349, true, (360019/1000000)⟩, ⟨235, true, (215409/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨236, true, (179687/1000000)⟩, ⟨36, true, (10459/62500)⟩, ⟨469, true, (46141/250000)⟩, ⟨179, true, (27353/250000)⟩, ⟨169, true, (97137/1000000)⟩, ⟨356, true, (357449/1000000)⟩, ⟨235, true, (215409/500000)⟩, ⟨13, true, (195003/500000)⟩, ⟨367, true, (105931/1000000)⟩, ⟨47, true, (140223/1000000)⟩, ⟨246, true, (172531/1000000)⟩, ⟨347, true, (108401/1000000)⟩, ⟨479, true, (79309/500000)⟩, ⟨147, true, (189121/1000000)⟩, ⟨78, true, (150869/1000000)⟩, ⟨156, true, (77643/500000)⟩, ⟨146, true, (161993/1000000)⟩, ⟨369, true, (30199/250000)⟩, ⟨358, true, (19861/200000)⟩, ⟨578, true, (58287/500000)⟩, ⟨457, true, (23481/250000)⟩, ⟨38, true, (100721/1000000)⟩, ⟨468, true, (81369/250000)⟩, ⟨359, true, (179587/500000)⟩, ⟨279, true, (357809/1000000)⟩, ⟨259, true, (353119/1000000)⟩, ⟨35, true, (716209/1000000)⟩, ⟨237, true, (160681/1000000)⟩, ⟨27, true, (125369/1000000)⟩, ⟨45, true, (395333/1000000)⟩, ⟨456, true, (209333/1000000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨349, false, (25790506429/31500500000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (25987630283/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 30, 31, 34, 36, 44, 45, 48, 62, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,7, false⟩, [41, 2, 67, 70, 28, 64, 24], ⟨267, true, (32523/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [39, 12, 65, 28, 74, 27, 30], ⟨57, true, (36893/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [40, 13, 66, 29, 73, 3, 72], ⟨67, true, (4139/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [41, 14, 67, 30, 66, 8, 33], ⟨567, true, (79293/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [42, 15, 68, 31, 29, 27, 55], ⟨579, true, (17323/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [41, 60, 67, 5, 30, 28, 54], ⟨569, true, (4179/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [42, 61, 68, 6, 30, 59, 9], ⟨679, true, (67391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 24, 67, 7, 79, 14, 75], ⟨16, true, (64841/500000)⟩⟩]
def state54 : List Endpoint := [⟨16, true, (64841/500000)⟩, ⟨679, true, (67391/500000)⟩, ⟨569, true, (4179/25000)⟩, ⟨579, true, (17323/100000)⟩, ⟨567, true, (79293/500000)⟩, ⟨67, true, (4139/40000)⟩, ⟨57, true, (36893/100000)⟩, ⟨267, true, (32523/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [42, 23, 70, 71, 72, 28, 21], ⟨467, true, (6497/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 21, 62, 20, 64, 25, 13], ⟨167, true, (12673/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [42, 6, 18, 66, 84, 83, 81], ⟨27, true, (125381/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [43, 7, 19, 67, 69, 63, 33], ⟨478, true, (32133/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [43, 60, 31, 8, 38, 13, 33], ⟨37, true, (206799/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [44, 61, 32, 9, 19, 13, 79], ⟨237, true, (40189/250000)⟩⟩, ⟨.polynomial 36, [11, 22], ⟨35, true, (22383/31250)⟩⟩, ⟨.polynomial 37, [12, 63], ⟨58, true, (28133/40000)⟩⟩]
def state55 : List Endpoint := [⟨58, true, (28133/40000)⟩, ⟨35, true, (22383/31250)⟩, ⟨237, true, (40189/250000)⟩, ⟨37, true, (206799/1000000)⟩, ⟨478, true, (32133/250000)⟩, ⟨27, true, (125381/1000000)⟩, ⟨167, true, (12673/125000)⟩, ⟨467, true, (6497/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 38, [3, 25, 27], ⟨34, true, (455423/1000000)⟩⟩, ⟨.polynomial 62, [63, 15, 73], ⟨37, false, (82913/200000)⟩⟩, ⟨.polynomial 39, [19, 10, 73], ⟨13, true, (195013/500000)⟩⟩, ⟨.polynomial 40, [28, 33, 7], ⟨48, true, (52453/125000)⟩⟩, ⟨.polynomial 41, [90, 87, 22], ⟨49, true, (92641/250000)⟩⟩, ⟨.polynomial 43, [31, 81, 23], ⟨249, true, (90019/200000)⟩⟩, ⟨.polynomial 45, [85, 82, 16], ⟨259, true, (8829/25000)⟩⟩, ⟨.polynomial 46, [85, 22, 13], ⟨127, true, (81119/250000)⟩⟩]
def state56 : List Endpoint := [⟨127, true, (81119/250000)⟩, ⟨259, true, (8829/25000)⟩, ⟨249, true, (90019/200000)⟩, ⟨49, true, (92641/250000)⟩, ⟨48, true, (52453/125000)⟩, ⟨13, true, (195013/500000)⟩, ⟨37, false, (82913/200000)⟩, ⟨34, true, (455423/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 47, [23, 84, 17], ⟨279, true, (178937/500000)⟩⟩, ⟨.polynomial 48, [81, 33, 21], ⟨356, true, (357517/1000000)⟩⟩, ⟨.polynomial 49, [82, 79, 21], ⟨359, true, (35923/100000)⟩⟩, ⟨.polynomial 50, [18, 15, 75], ⟨468, true, (81371/250000)⟩⟩, ⟨.polynomial 2, [11, 97, 13, 98, 72], ⟨36, true, (83679/500000)⟩⟩, ⟨.polynomial 3, [99, 13, 9, 98, 73], ⟨68, true, (160397/1000000)⟩⟩, ⟨.polynomial 4, [104, 48, 15, 96, 67], ⟨38, true, (12591/125000)⟩⟩, ⟨.polynomial 57, [60, 87, 29, 90, 77], ⟨457, true, (23483/250000)⟩⟩]
def state57 : List Endpoint := [⟨457, true, (23483/250000)⟩, ⟨38, true, (12591/125000)⟩, ⟨68, true, (160397/1000000)⟩, ⟨36, true, (83679/500000)⟩, ⟨468, true, (81371/250000)⟩, ⟨359, true, (35923/100000)⟩, ⟨356, true, (357517/1000000)⟩, ⟨279, true, (178937/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨457, true, (23483/250000)⟩, ⟨38, true, (12591/125000)⟩, ⟨68, true, (160397/1000000)⟩, ⟨36, true, (83679/500000)⟩, ⟨468, true, (81371/250000)⟩, ⟨359, true, (35923/100000)⟩, ⟨356, true, (357517/1000000)⟩, ⟨279, true, (178937/500000)⟩, ⟨127, true, (81119/250000)⟩, ⟨259, true, (8829/25000)⟩, ⟨249, true, (90019/200000)⟩, ⟨49, true, (92641/250000)⟩, ⟨48, true, (52453/125000)⟩, ⟨13, true, (195013/500000)⟩, ⟨37, false, (82913/200000)⟩, ⟨34, true, (455423/1000000)⟩, ⟨58, true, (28133/40000)⟩, ⟨35, true, (22383/31250)⟩, ⟨237, true, (40189/250000)⟩, ⟨37, true, (206799/1000000)⟩, ⟨27, true, (125381/1000000)⟩, ⟨16, true, (64841/500000)⟩, ⟨567, true, (79293/500000)⟩, ⟨67, true, (4139/40000)⟩, ⟨57, true, (36893/100000)⟩, ⟨169, true, (97137/1000000)⟩, ⟨78, true, (150869/1000000)⟩, ⟨45, true, (395333/1000000)⟩, ⟨456, true, (209333/1000000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨125, false, (51914592109/63001000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (276813154627/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 28, 29, 30, 36, 46, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 5, [13, 45, 64, 53, 37], ⟨139, true, (26401/200000)⟩⟩, ⟨.polynomial 63, [25, 51, 27, 53, 15], ⟨578, true, (116607/1000000)⟩⟩, ⟨.polynomial 8, [3, 50, 18, 56, 40], ⟨358, true, (49653/500000)⟩⟩, ⟨.polynomial 9, [54, 14, 28, 18, 2, 69, 42], ⟨369, true, (120821/1000000)⟩⟩, ⟨.polynomial 52, [59, 24, 31, 22, 21, 64, 47], ⟨257, true, (8859/50000)⟩⟩, ⟨.polynomial 12, [58, 61, 56, 14, 11, 62, 37], ⟨156, true, (19413/125000)⟩⟩, ⟨.polynomial 13, [29, 3, 50, 23, 8, 58, 36], ⟨78, true, (150879/1000000)⟩⟩, ⟨.polynomial 14, [68, 59, 15, 62, 67, 60, 41], ⟨147, true, (23641/125000)⟩⟩]
def state58 : List Endpoint := [⟨147, true, (23641/125000)⟩, ⟨78, true, (150879/1000000)⟩, ⟨156, true, (19413/125000)⟩, ⟨257, true, (8859/50000)⟩, ⟨369, true, (120821/1000000)⟩, ⟨358, true, (49653/500000)⟩, ⟨578, true, (116607/1000000)⟩, ⟨139, true, (26401/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 15, [68, 13, 15, 63, 18, 60, 42], ⟨479, true, (2479/15625)⟩⟩, ⟨.polynomial 53, [36, 59, 57, 28, 21, 61, 45], ⟨347, true, (27103/250000)⟩⟩, ⟨.polynomial 22, [80, 10, 27, 70, 79, 0, 44], ⟨47, true, (140233/1000000)⟩⟩, ⟨.polynomial 23, [28, 55, 8, 34, 12, 33, 47], ⟨367, true, (52973/500000)⟩⟩, ⟨.polynomial 25, [31, 1, 2], ⟨34, true, (113861/250000)⟩⟩, ⟨.polynomial 26, [16, 34, 64], ⟨13, true, (9751/25000)⟩⟩, ⟨.polynomial 55, [32, 74, 4], ⟨234, true, (45271/125000)⟩⟩, ⟨.polynomial 30, [33, 10, 67], ⟨235, true, (53867/125000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (53867/125000)⟩, ⟨234, true, (45271/125000)⟩, ⟨13, true, (9751/25000)⟩, ⟨34, true, (113861/250000)⟩, ⟨367, true, (52973/500000)⟩, ⟨47, true, (140233/1000000)⟩, ⟨347, true, (27103/250000)⟩, ⟨479, true, (2479/15625)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 33, [6, 65, 7], ⟨349, true, (90017/250000)⟩⟩, ⟨.polynomial 34, [69, 5, 39], ⟨356, true, (89383/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 0, 83, 21, 82, 17, 63], ⟨169, true, (48569/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [60, 70, 40, 22, 30, 2, 65], ⟨469, true, (46147/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [60, 48, 85, 86, 7, 37], ⟨36, true, (167361/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [61, 49, 86, 87, 91, 6, 5], ⟨236, true, (44929/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [57, 12, 82, 40, 91, 39, 49], ⟨57, true, (368949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [58, 13, 83, 41, 90, 2, 89], ⟨67, true, (51739/500000)⟩⟩]
def state60 : List Endpoint := [⟨67, true, (51739/500000)⟩, ⟨57, true, (368949/1000000)⟩, ⟨236, true, (44929/250000)⟩, ⟨36, true, (167361/1000000)⟩, ⟨469, true, (46147/250000)⟩, ⟨169, true, (48569/500000)⟩, ⟨356, true, (89383/250000)⟩, ⟨349, true, (90017/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [59, 14, 84, 42, 83, 6, 52], ⟨567, true, (158611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [60, 15, 85, 43, 34, 30, 72], ⟨579, true, (173249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [59, 77, 84, 4, 35, 31, 71], ⟨569, true, (83587/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [59, 23, 83, 5, 95, 13, 91], ⟨16, true, (64843/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [59, 22, 86, 87, 88, 28, 20], ⟨467, true, (51977/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [59, 4, 17, 81, 99, 98, 96], ⟨27, true, (62693/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [60, 5, 18, 82, 84, 78, 34], ⟨478, true, (128533/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [60, 75, 29, 6, 48, 10, 32], ⟨37, true, (206817/1000000)⟩⟩]
def state61 : List Endpoint := [⟨37, true, (206817/1000000)⟩, ⟨478, true, (128533/1000000)⟩, ⟨27, true, (62693/500000)⟩, ⟨467, true, (51977/500000)⟩, ⟨16, true, (64843/500000)⟩, ⟨569, true, (83587/500000)⟩, ⟨579, true, (173249/1000000)⟩, ⟨567, true, (158611/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨37, true, (206817/1000000)⟩, ⟨478, true, (128533/1000000)⟩, ⟨27, true, (62693/500000)⟩, ⟨467, true, (51977/500000)⟩, ⟨16, true, (64843/500000)⟩, ⟨569, true, (83587/500000)⟩, ⟨579, true, (173249/1000000)⟩, ⟨567, true, (158611/1000000)⟩, ⟨67, true, (51739/500000)⟩, ⟨57, true, (368949/1000000)⟩, ⟨236, true, (44929/250000)⟩, ⟨36, true, (167361/1000000)⟩, ⟨469, true, (46147/250000)⟩, ⟨169, true, (48569/500000)⟩, ⟨235, true, (53867/125000)⟩, ⟨367, true, (52973/500000)⟩, ⟨47, true, (140233/1000000)⟩, ⟨347, true, (27103/250000)⟩, ⟨78, true, (150879/1000000)⟩, ⟨358, true, (49653/500000)⟩, ⟨578, true, (116607/1000000)⟩, ⟨45, true, (395333/1000000)⟩, ⟨456, true, (209333/1000000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (68619861/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 20, 21, 22, 25, 29, 30, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [23, 35, 20, 7, 14, 10, 49], ⟨237, true, (10049/62500)⟩⟩, ⟨.polynomial 36, [9, 16], ⟨35, true, (358137/500000)⟩⟩, ⟨.polynomial 37, [10, 37], ⟨58, true, (21979/31250)⟩⟩, ⟨.polynomial 38, [3, 19, 20], ⟨34, true, (227731/500000)⟩⟩, ⟨.polynomial 62, [37, 13, 46], ⟨37, false, (207273/500000)⟩⟩, ⟨.polynomial 39, [16, 9, 46], ⟨13, true, (390047/1000000)⟩⟩, ⟨.polynomial 40, [22, 24, 7], ⟨48, true, (83929/200000)⟩⟩, ⟨.polynomial 41, [60, 57, 19], ⟨49, true, (92647/250000)⟩⟩]
def state62 : List Endpoint := [⟨49, true, (92647/250000)⟩, ⟨48, true, (83929/200000)⟩, ⟨13, true, (390047/1000000)⟩, ⟨37, false, (207273/500000)⟩, ⟨34, true, (227731/500000)⟩, ⟨58, true, (21979/31250)⟩, ⟨35, true, (358137/500000)⟩, ⟨237, true, (10049/62500)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 45, [55, 54, 13], ⟨259, true, (176587/500000)⟩⟩, ⟨.polynomial 49, [51, 48, 15], ⟨359, true, (359249/1000000)⟩⟩, ⟨.polynomial 50, [13, 11, 45], ⟨468, true, (325487/1000000)⟩⟩, ⟨.polynomial 2, [7, 63, 9, 64, 43], ⟨36, true, (83683/500000)⟩⟩, ⟨.polynomial 3, [65, 9, 5, 64, 44], ⟨68, true, (160401/1000000)⟩⟩, ⟨.polynomial 4, [70, 32, 11, 62, 39], ⟨38, true, (10073/100000)⟩⟩, ⟨.polynomial 57, [35, 56, 23, 59, 47], ⟨457, true, (46967/500000)⟩⟩, ⟨.polynomial 5, [9, 51, 66, 58, 44], ⟨139, true, (16501/125000)⟩⟩]
def state63 : List Endpoint := [⟨139, true, (16501/125000)⟩, ⟨457, true, (46967/500000)⟩, ⟨38, true, (10073/100000)⟩, ⟨68, true, (160401/1000000)⟩, ⟨36, true, (83683/500000)⟩, ⟨468, true, (325487/1000000)⟩, ⟨359, true, (359249/1000000)⟩, ⟨259, true, (176587/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 63, [25, 56, 34, 58, 11], ⟨578, true, (116619/1000000)⟩⟩, ⟨.polynomial 8, [3, 55, 14, 61, 47], ⟨358, true, (99307/1000000)⟩⟩, ⟨.polynomial 9, [59, 10, 31, 14, 2, 71, 49], ⟨369, true, (12083/100000)⟩⟩, ⟨.polynomial 52, [64, 21, 40, 18, 17, 67, 53], ⟨257, true, (177197/1000000)⟩⟩, ⟨.polynomial 13, [28, 2, 55, 18, 7, 62, 44], ⟨78, true, (150883/1000000)⟩⟩, ⟨.polynomial 53, [42, 61, 59, 21, 14, 63, 49], ⟨347, true, (108417/1000000)⟩⟩, ⟨.polynomial 22, [79, 7, 20, 70, 78, 0, 48], ⟨47, true, (70119/500000)⟩⟩, ⟨.polynomial 23, [21, 58, 5, 31, 9, 30, 51], ⟨367, true, (3311/31250)⟩⟩]
def state64 : List Endpoint := [⟨367, true, (3311/31250)⟩, ⟨47, true, (70119/500000)⟩, ⟨347, true, (108417/1000000)⟩, ⟨78, true, (150883/1000000)⟩, ⟨257, true, (177197/1000000)⟩, ⟨369, true, (12083/100000)⟩, ⟨358, true, (99307/1000000)⟩, ⟨578, true, (116619/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 25, [24, 1, 2], ⟨34, true, (28467/62500)⟩⟩, ⟨.polynomial 26, [13, 29, 66], ⟨13, true, (97513/250000)⟩⟩, ⟨.polynomial 28, [3, 5, 27], ⟨48, true, (209827/500000)⟩⟩, ⟨.polynomial 55, [26, 75, 5], ⟨234, true, (362201/1000000)⟩⟩, ⟨.polynomial 30, [27, 8, 70], ⟨235, true, (430981/1000000)⟩⟩, ⟨.polynomial 34, [71, 5, 36], ⟨356, true, (357563/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [62, 52, 82, 83, 5, 28], ⟨36, true, (167367/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 53, 83, 84, 4, 28], ⟨68, true, (80201/500000)⟩⟩]
def state65 : List Endpoint := [⟨68, true, (80201/500000)⟩, ⟨36, true, (167367/1000000)⟩, ⟨356, true, (357563/1000000)⟩, ⟨235, true, (430981/1000000)⟩, ⟨234, true, (362201/1000000)⟩, ⟨48, true, (209827/500000)⟩, ⟨13, true, (97513/250000)⟩, ⟨34, true, (28467/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨68, true, (80201/500000)⟩, ⟨36, true, (167367/1000000)⟩, ⟨356, true, (357563/1000000)⟩, ⟨235, true, (430981/1000000)⟩, ⟨234, true, (362201/1000000)⟩, ⟨13, true, (97513/250000)⟩, ⟨367, true, (3311/31250)⟩, ⟨47, true, (70119/500000)⟩, ⟨347, true, (108417/1000000)⟩, ⟨78, true, (150883/1000000)⟩, ⟨369, true, (12083/100000)⟩, ⟨358, true, (99307/1000000)⟩, ⟨578, true, (116619/1000000)⟩, ⟨38, true, (10073/100000)⟩, ⟨468, true, (325487/1000000)⟩, ⟨359, true, (359249/1000000)⟩, ⟨259, true, (176587/500000)⟩, ⟨35, true, (358137/500000)⟩, ⟨237, true, (10049/62500)⟩, ⟨45, true, (395333/1000000)⟩, ⟨456, true, (209333/1000000)⟩, ⟨568, false, (612821/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (40856233141701/62750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 18, 21, 22, 23, 30, 31, 53, 54, 55, 56, 57, 58, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [27, 20, 45, 46, 50, 4, 3], ⟨236, true, (179727/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [26, 9, 43, 19, 50, 18, 20], ⟨57, true, (368957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [27, 10, 44, 20, 49, 3, 48], ⟨67, true, (103479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [28, 11, 45, 21, 44, 5, 23], ⟨567, true, (7931/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [29, 12, 46, 22, 20, 19, 36], ⟨579, true, (21657/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [28, 15, 45, 4, 53, 10, 49], ⟨16, true, (16211/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [28, 2, 12, 43, 56, 55, 53], ⟨27, true, (31347/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [29, 3, 13, 44, 45, 40, 21], ⟨478, true, (64267/500000)⟩⟩]
def state66 : List Endpoint := [⟨478, true, (64267/500000)⟩, ⟨27, true, (31347/250000)⟩, ⟨16, true, (16211/125000)⟩, ⟨579, true, (21657/125000)⟩, ⟨567, true, (7931/50000)⟩, ⟨67, true, (103479/1000000)⟩, ⟨57, true, (368957/1000000)⟩, ⟨236, true, (179727/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [29, 38, 20, 4, 25, 9, 21], ⟨37, true, (25853/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [30, 39, 21, 5, 12, 8, 52], ⟨237, true, (32159/200000)⟩⟩, ⟨.polynomial 36, [7, 16], ⟨35, true, (716281/1000000)⟩⟩, ⟨.polynomial 37, [8, 41], ⟨58, true, (703329/1000000)⟩⟩, ⟨.polynomial 38, [3, 19, 20], ⟨34, true, (455479/1000000)⟩⟩, ⟨.polynomial 40, [20, 22, 5], ⟨48, true, (83931/200000)⟩⟩, ⟨.polynomial 49, [51, 48, 9], ⟨359, true, (44907/125000)⟩⟩, ⟨.polynomial 2, [2, 60, 4, 61, 42], ⟨36, true, (167369/1000000)⟩⟩]
def state67 : List Endpoint := [⟨36, true, (167369/1000000)⟩, ⟨359, true, (44907/125000)⟩, ⟨48, true, (83931/200000)⟩, ⟨34, true, (455479/1000000)⟩, ⟨58, true, (703329/1000000)⟩, ⟨35, true, (716281/1000000)⟩, ⟨237, true, (32159/200000)⟩, ⟨37, true, (25853/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨36, true, (167369/1000000)⟩, ⟨359, true, (44907/125000)⟩, ⟨48, true, (83931/200000)⟩, ⟨58, true, (703329/1000000)⟩, ⟨35, true, (716281/1000000)⟩, ⟨237, true, (32159/200000)⟩, ⟨37, true, (25853/125000)⟩, ⟨478, true, (64267/500000)⟩, ⟨27, true, (31347/250000)⟩, ⟨16, true, (16211/125000)⟩, ⟨67, true, (103479/1000000)⟩, ⟨57, true, (368957/1000000)⟩, ⟨68, true, (80201/500000)⟩, ⟨358, true, (99307/1000000)⟩, ⟨45, true, (395333/1000000)⟩, ⟨356, false, (608463/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12947296433/15750250000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 27, 35, 38, 40, 42, 44, 45, 46, 47, 49, 51, 52, 53, 55, 58, 62, 65, 66] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 57, [14, 25, 11, 26, 18], ⟨457, true, (5871/62500)⟩⟩, ⟨.polynomial 52, [27, 9, 15, 6, 5, 28, 20], ⟨257, true, (177203/1000000)⟩⟩, ⟨.polynomial 13, [12, 15, 22, 6, 14, 27, 17], ⟨78, true, (37721/250000)⟩⟩, ⟨.polynomial 53, [17, 26, 25, 9, 5, 28, 20], ⟨347, true, (54209/500000)⟩⟩, ⟨.polynomial 22, [34, 3, 8, 31, 33, 0, 20], ⟨47, true, (140239/1000000)⟩⟩, ⟨.polynomial 26, [5, 14, 29], ⟨13, true, (390057/1000000)⟩⟩, ⟨.polynomial 28, [1, 3, 13], ⟨48, true, (419657/1000000)⟩⟩, ⟨.polynomial 30, [12, 5, 32], ⟨235, true, (215499/500000)⟩⟩]
def state68 : List Endpoint := [⟨235, true, (215499/500000)⟩, ⟨48, true, (419657/1000000)⟩, ⟨13, true, (390057/1000000)⟩, ⟨47, true, (140239/1000000)⟩, ⟨347, true, (54209/500000)⟩, ⟨78, true, (37721/250000)⟩, ⟨257, true, (177203/1000000)⟩, ⟨457, true, (5871/62500)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-716281/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-390057/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-419657/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-703329/1000000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-215499/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-44907/125000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (716281/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((716281/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (390057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((390057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (419657/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((419657/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (703329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((703329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (215499/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((215499/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (44907/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((44907/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(17259/40000)), ((31/251),(445497/1000000)), ((594689/1000000),(220/251)), ((271581/500000),(220/251)), ((271581/500000),(220/251)), ((22741/40000),(220/251)), ((43301/200000),(463027/1000000)), ((307363/1000000),(110777/200000)), ((126701/250000),(156699/200000)), ((138597/500000),(110777/200000)), ((190579/250000),1), ((31/251),(110579/250000)), ((31/251),(517239/1000000)), ((183857/250000),1)]

def box0 : Box := [((31/251),(17259/40000)), ((31/251),(445497/1000000)), ((592643/1000000),(220/251)), ((271581/500000),(220/251)), ((270257/500000),(220/251)), ((22741/40000),(220/251)), ((43301/200000),(1159/2500)), ((30679/100000),(110777/200000)), ((505983/1000000),(156699/200000)), ((276373/1000000),(110777/200000)), ((190579/250000),1), ((31/251),(221939/500000)), ((31/251),(517239/1000000)), ((182977/250000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(592643/1000000)⟩, ⟨1,0,false,(17259/40000)⟩, ⟨1,5,true,(22741/40000)⟩, ⟨2,3,true,(271581/500000)⟩, ⟨3,10,true,(190579/250000)⟩, ⟨3,11,false,(221939/500000)⟩, ⟨4,1,false,(445497/1000000)⟩, ⟨5,12,false,(517239/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,13,true,(183857/250000)⟩, ⟨7,9,true,(138597/500000)⟩, ⟨8,7,true,(307363/1000000)⟩, ⟨9,8,true,(126701/250000)⟩, ⟨10,4,true,(271581/500000)⟩, ⟨0,2,true,(594689/1000000)⟩, ⟨3,11,false,(110579/250000)⟩, ⟨11,6,false,(463027/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  exact coordinate_bounds p hbox hs hstate68


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmppp
