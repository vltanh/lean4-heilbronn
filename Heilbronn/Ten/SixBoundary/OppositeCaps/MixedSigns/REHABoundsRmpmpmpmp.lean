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

/-! The scalar contradiction of the HA/RE route BoundsRmpmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmpmp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨458, false, (49064331/125500000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16260739928881/62750000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (49064331/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((49064331/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((166001407571509/251000000000000))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (16260739928881/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-16260739928881/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 4 0 2 5 8
def clause : Clause := [[(-1,[25, 348]), (1,[258, 34]), (-1,[58, 234]), (-1,[28, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (-1,[258, 46]), (1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (9,5,4,3,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 4 7 2 3 5 9
def clause : Clause := [[(1,[235, 479]), (-1,[359, 247]), (-1,[259, 347]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 9 5 4 3 2 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 69, 63], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [82, 68, 80, 74, 22], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [78, 71, 77, 73, 21], ⟨36, true, (122101/1000000)⟩⟩, ⟨.polynomial 3, [74, 70, 73, 72, 22], ⟨68, true, (68411/500000)⟩⟩, ⟨.polynomial 4, [80, 44, 79, 47, 7], ⟨37, true, (85847/500000)⟩⟩, ⟨.polynomial 5, [66, 46, 65, 50, 7], ⟨235, true, (257411/1000000)⟩⟩, ⟨.polynomial 6, [67, 46, 0, 49, 9], ⟨237, true, (53033/500000)⟩⟩, ⟨.polynomial 7, [66, 45, 65, 46, 19], ⟨389, true, (57431/500000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (57431/500000)⟩, ⟨237, true, (53033/500000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨37, true, (85847/500000)⟩, ⟨68, true, (68411/500000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨568, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 48, 51, 49, 11], ⟨137, true, (209467/1000000)⟩⟩, ⟨.polynomial 9, [66, 52, 65, 53, 22], ⟨147, true, (149273/1000000)⟩⟩, ⟨.polynomial 10, [55, 36, 51, 42, 11], ⟨359, true, (159901/1000000)⟩⟩, ⟨.polynomial 11, [85, 37, 76, 52, 27], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 12, [65, 49, 62, 53, 23], ⟨156, true, (61177/500000)⟩⟩, ⟨.polynomial 13, [11, 52, 80, 72, 18], ⟨38, true, (28241/250000)⟩⟩, ⟨.polynomial 14, [81, 37, 10, 39, 13], ⟨78, true, (1119/10000)⟩⟩, ⟨.polynomial 15, [56, 11, 2, 1, 52, 82, 29], ⟨356, true, (100157/500000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (100157/500000)⟩, ⟨78, true, (1119/10000)⟩, ⟨38, true, (28241/250000)⟩, ⟨156, true, (61177/500000)⟩, ⟨139, true, (2279/20000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨147, true, (149273/1000000)⟩, ⟨137, true, (209467/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 65, 51, 9, 57, 72, 18], ⟨257, true, (31991/200000)⟩⟩, ⟨.polynomial 17, [58, 64, 54, 68, 1, 65, 27], ⟨156, true, (124617/1000000)⟩⟩, ⟨.polynomial 18, [97, 60, 85, 79, 16, 63, 40], ⟨258, true, (298361/1000000)⟩⟩, ⟨.polynomial 19, [99, 56, 90, 79, 96, 63, 39], ⟨246, true, (69211/500000)⟩⟩, ⟨.polynomial 20, [92, 57, 89, 64, 91, 61, 40], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 21, [90, 12, 85, 62, 89, 58, 41], ⟨567, true, (143467/1000000)⟩⟩, ⟨.polynomial 22, [2, 10, 69, 66, 76, 59, 33], ⟨469, true, (2757/20000)⟩⟩, ⟨.polynomial 23, [75, 11, 70, 64, 74, 60, 34], ⟨569, true, (130007/1000000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (130007/1000000)⟩, ⟨469, true, (2757/20000)⟩, ⟨567, true, (143467/1000000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨246, true, (69211/500000)⟩, ⟨258, true, (298361/1000000)⟩, ⟨156, true, (124617/1000000)⟩, ⟨257, true, (31991/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [56, 17, 75, 67, 78, 64, 33], ⟨379, true, (4669/50000)⟩⟩, ⟨.polynomial 25, [104, 55, 6, 96, 23, 4, 40], ⟨246, true, (142679/1000000)⟩⟩, ⟨.polynomial 26, [105, 55, 93, 82, 24, 60, 31], ⟨47, true, (60563/500000)⟩⟩, ⟨.polynomial 27, [66, 93, 94, 64, 13, 9, 48], ⟨168, true, (1193/10000)⟩⟩, ⟨.polynomial 28, [67, 90, 95, 64, 14, 4, 49], ⟨689, true, (23999/200000)⟩⟩, ⟨.polynomial 29, [24, 2, 72], ⟨34, true, (19291/50000)⟩⟩, ⟨.polynomial 30, [101, 99, 9], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 31, [4, 16, 60], ⟨48, true, (163013/500000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (163013/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (19291/50000)⟩, ⟨689, true, (23999/200000)⟩, ⟨168, true, (1193/10000)⟩, ⟨47, true, (60563/500000)⟩, ⟨246, true, (142679/1000000)⟩, ⟨379, true, (4669/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [98, 28, 4], ⟨18, true, (174561/500000)⟩⟩, ⟨.polynomial 33, [29, 95, 4], ⟨89, true, (349817/1000000)⟩⟩, ⟨.polynomial 34, [27, 90, 77], ⟨234, true, (146033/500000)⟩⟩, ⟨.polynomial 35, [9, 82, 12], ⟨249, true, (373529/1000000)⟩⟩, ⟨.polynomial 36, [88, 83, 12], ⟨259, true, (316007/1000000)⟩⟩, ⟨.polynomial 37, [20, 83, 62], ⟨258, true, (69191/200000)⟩⟩, ⟨.polynomial 38, [81, 13, 66], ⟨349, true, (13969/50000)⟩⟩, ⟨.polynomial 39, [4], ⟨123, true, (146033/500000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (146033/500000)⟩, ⟨349, true, (13969/50000)⟩, ⟨258, true, (69191/200000)⟩, ⟨259, true, (316007/1000000)⟩, ⟨249, true, (373529/1000000)⟩, ⟨234, true, (146033/500000)⟩, ⟨89, true, (349817/1000000)⟩, ⟨18, true, (174561/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨123, true, (146033/500000)⟩, ⟨349, true, (13969/50000)⟩, ⟨258, true, (69191/200000)⟩, ⟨259, true, (316007/1000000)⟩, ⟨249, true, (373529/1000000)⟩, ⟨234, true, (146033/500000)⟩, ⟨89, true, (349817/1000000)⟩, ⟨18, true, (174561/500000)⟩, ⟨48, true, (163013/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (19291/50000)⟩, ⟨47, true, (60563/500000)⟩, ⟨246, true, (142679/1000000)⟩, ⟨567, true, (143467/1000000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨156, true, (124617/1000000)⟩, ⟨356, true, (100157/500000)⟩, ⟨38, true, (28241/250000)⟩, ⟨139, true, (2279/20000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨147, true, (149273/1000000)⟩, ⟨137, true, (209467/1000000)⟩, ⟨389, true, (57431/500000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16260739928881/62750000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 18, 19, 22, 24, 26, 28, 29, 30, 31, 32, 34, 37, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 90, 92, 93, 95, 96, 97, 99, 102, 105, 106, 107, 109, 111, 115, 117, 118, 119, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [44, 16, 78, 24, 75, 18, 48], ⟨169, true, (47611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [44, 58, 77, 25, 7, 23, 47], ⟨689, true, (132269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [44, 16, 80, 81, 12, 82], ⟨36, true, (25747/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [45, 17, 81, 82, 11, 80], ⟨68, true, (28687/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [46, 18, 82, 83, 88, 9, 27], ⟨236, true, (144111/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [47, 19, 83, 84, 30, 75, 7], ⟨268, true, (40521/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [48, 20, 84, 85, 46, 32], ⟨468, false, (298097/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [49, 21, 85, 86, 45, 60], ⟨568, false, (616913/1000000)⟩⟩]
def state5 : List Endpoint := [⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨268, true, (40521/250000)⟩, ⟨236, true, (144111/1000000)⟩, ⟨68, true, (28687/200000)⟩, ⟨36, true, (25747/200000)⟩, ⟨689, true, (132269/1000000)⟩, ⟨169, true, (47611/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 65, 75, 3, 12, 9, 59], ⟨469, true, (19849/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [45, 66, 76, 4, 12, 28, 57], ⟨569, true, (133851/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [42, 60, 74, 81, 93, 19, 87], ⟨57, true, (350947/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [43, 61, 75, 82, 92, 90, 7], ⟨67, true, (50053/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [43, 27, 79, 80, 17, 75, 74], ⟨346, true, (154591/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [44, 28, 80, 81, 84, 67, 33], ⟨467, true, (99333/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [43, 12, 79, 8, 96, 21, 89], ⟨16, true, (4807/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [43, 69, 74, 76, 25, 95], ⟨37, true, (181023/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (181023/1000000)⟩, ⟨16, true, (4807/40000)⟩, ⟨467, true, (99333/1000000)⟩, ⟨346, true, (154591/500000)⟩, ⟨67, true, (50053/500000)⟩, ⟨57, true, (350947/1000000)⟩, ⟨569, true, (133851/1000000)⟩, ⟨469, true, (19849/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [44, 70, 75, 77, 16, 88, 85], ⟨127, true, (348257/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [10, 62, 67, 3, 22, 12, 90], ⟨237, true, (16503/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [10, 63, 65, 31, 95, 14], ⟨78, true, (126243/1000000)⟩⟩, ⟨.polynomial 40, [22, 54], ⟨359, true, (187357/1000000)⟩⟩, ⟨.polynomial 41, [8, 65], ⟨58, true, (174989/250000)⟩⟩, ⟨.polynomial 42, [5, 32, 82], ⟨34, true, (395149/1000000)⟩⟩, ⟨.polynomial 43, [19, 7, 79], ⟨13, true, (34191/100000)⟩⟩, ⟨.polynomial 44, [34, 4, 73], ⟨48, true, (340369/1000000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (340369/1000000)⟩, ⟨13, true, (34191/100000)⟩, ⟨34, true, (395149/1000000)⟩, ⟨58, true, (174989/250000)⟩, ⟨359, true, (187357/1000000)⟩, ⟨78, true, (126243/1000000)⟩, ⟨237, true, (16503/125000)⟩, ⟨127, true, (348257/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [103, 98, 15], ⟨49, true, (43099/125000)⟩⟩, ⟨.polynomial 46, [7, 96, 86], ⟨234, true, (39753/125000)⟩⟩, ⟨.polynomial 47, [21, 93, 83], ⟨123, true, (330111/1000000)⟩⟩, ⟨.polynomial 48, [22, 92, 83], ⟨239, true, (330111/1000000)⟩⟩, ⟨.polynomial 49, [40, 93, 19], ⟨249, true, (394471/1000000)⟩⟩, ⟨.polynomial 50, [97, 94, 19], ⟨259, true, (319851/1000000)⟩⟩, ⟨.polynomial 51, [16, 80, 75], ⟨468, true, (285333/1000000)⟩⟩, ⟨.polynomial 1, [115, 10, 114, 48, 75], ⟨28, true, (55113/500000)⟩⟩]
def state8 : List Endpoint := [⟨28, true, (55113/500000)⟩, ⟨468, true, (285333/1000000)⟩, ⟨259, true, (319851/1000000)⟩, ⟨249, true, (394471/1000000)⟩, ⟨239, true, (330111/1000000)⟩, ⟨123, true, (330111/1000000)⟩, ⟨234, true, (39753/125000)⟩, ⟨49, true, (43099/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨28, true, (55113/500000)⟩, ⟨468, true, (285333/1000000)⟩, ⟨259, true, (319851/1000000)⟩, ⟨249, true, (394471/1000000)⟩, ⟨239, true, (330111/1000000)⟩, ⟨123, true, (330111/1000000)⟩, ⟨234, true, (39753/125000)⟩, ⟨49, true, (43099/125000)⟩, ⟨48, true, (340369/1000000)⟩, ⟨13, true, (34191/100000)⟩, ⟨34, true, (395149/1000000)⟩, ⟨58, true, (174989/250000)⟩, ⟨359, true, (187357/1000000)⟩, ⟨237, true, (16503/125000)⟩, ⟨127, true, (348257/1000000)⟩, ⟨16, true, (4807/40000)⟩, ⟨467, true, (99333/1000000)⟩, ⟨346, true, (154591/500000)⟩, ⟨67, true, (50053/500000)⟩, ⟨57, true, (350947/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨268, true, (40521/250000)⟩, ⟨169, true, (47611/500000)⟩, ⟨258, true, (69191/200000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨137, true, (209467/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16260739928881/62750000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 31, 34, 41, 53, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113, 114, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 3, [74, 11, 8, 73, 41], ⟨68, true, (146289/1000000)⟩⟩, ⟨.polynomial 4, [11, 57, 76, 59, 29], ⟨37, true, (45717/250000)⟩⟩, ⟨.polynomial 7, [72, 14, 6, 57, 39], ⟨389, true, (72727/500000)⟩⟩, ⟨.polynomial 52, [63, 57, 20, 60, 30], ⟨356, true, (216443/1000000)⟩⟩, ⟨.polynomial 11, [13, 51, 76, 61, 43], ⟨139, true, (24563/200000)⟩⟩, ⟨.polynomial 13, [5, 60, 16, 75, 35], ⟨38, true, (115993/1000000)⟩⟩, ⟨.polynomial 14, [17, 50, 5, 52, 26], ⟨78, true, (127571/1000000)⟩⟩, ⟨.polynomial 53, [61, 14, 30, 17, 2, 81, 47], ⟨369, true, (107723/1000000)⟩⟩]
def state9 : List Endpoint := [⟨369, true, (107723/1000000)⟩, ⟨78, true, (127571/1000000)⟩, ⟨38, true, (115993/1000000)⟩, ⟨139, true, (24563/200000)⟩, ⟨356, true, (216443/1000000)⟩, ⟨389, true, (72727/500000)⟩, ⟨37, true, (45717/250000)⟩, ⟨68, true, (146289/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [14, 23, 67, 84, 13, 82, 41], ⟨36, true, (13483/100000)⟩⟩, ⟨.polynomial 16, [69, 23, 62, 22, 66, 77, 36], ⟨257, true, (92829/500000)⟩⟩, ⟨.polynomial 55, [69, 72, 64, 13, 27, 73, 45], ⟨146, true, (6093/40000)⟩⟩, ⟨.polynomial 17, [68, 73, 65, 13, 7, 74, 46], ⟨156, true, (26331/200000)⟩⟩, ⟨.polynomial 20, [37, 66, 85, 71, 86, 69, 54], ⟨456, true, (25257/125000)⟩⟩, ⟨.polynomial 21, [86, 39, 31, 70, 32, 67, 55], ⟨567, true, (39827/250000)⟩⟩, ⟨.polynomial 23, [79, 9, 76, 71, 16, 68, 50], ⟨569, true, (137013/1000000)⟩⟩, ⟨.polynomial 24, [66, 28, 17, 73, 18, 71, 49], ⟨379, true, (29753/250000)⟩⟩]
def state10 : List Endpoint := [⟨379, true, (29753/250000)⟩, ⟨569, true, (137013/1000000)⟩, ⟨567, true, (39827/250000)⟩, ⟨456, true, (25257/125000)⟩, ⟨156, true, (26331/200000)⟩, ⟨146, true, (6093/40000)⟩, ⟨257, true, (92829/500000)⟩, ⟨36, true, (13483/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [94, 17, 40, 90, 16, 3, 54], ⟨246, true, (76471/500000)⟩⟩, ⟨.polynomial 26, [95, 66, 28, 85, 17, 69, 47], ⟨47, true, (61291/500000)⟩⟩, ⟨.polynomial 56, [30, 86, 20, 76, 22, 70, 55], ⟨479, true, (20683/200000)⟩⟩, ⟨.polynomial 27, [74, 34, 30, 73, 13, 7, 62], ⟨168, true, (16243/125000)⟩⟩, ⟨.polynomial 28, [75, 91, 31, 12, 14, 5, 63], ⟨689, true, (133761/1000000)⟩⟩, ⟨.polynomial 29, [19, 3, 79], ⟨34, true, (7969/20000)⟩⟩, ⟨.polynomial 30, [96, 95, 9], ⟨45, true, (48507/125000)⟩⟩, ⟨.polynomial 31, [5, 16, 72], ⟨48, true, (343153/1000000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (343153/1000000)⟩, ⟨45, true, (48507/125000)⟩, ⟨34, true, (7969/20000)⟩, ⟨689, true, (133761/1000000)⟩, ⟨168, true, (16243/125000)⟩, ⟨479, true, (20683/200000)⟩, ⟨47, true, (61291/500000)⟩, ⟨246, true, (76471/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [39, 23, 4], ⟨18, true, (49551/125000)⟩⟩, ⟨.polynomial 36, [90, 87, 10], ⟨259, true, (323013/1000000)⟩⟩, ⟨.polynomial 37, [16, 87, 72], ⟨258, true, (185829/500000)⟩⟩, ⟨.polynomial 57, [91, 49, 7], ⟨128, true, (96257/250000)⟩⟩, ⟨.polynomial 58, [50, 90, 7], ⟨289, true, (77769/200000)⟩⟩, ⟨.polynomial 38, [87, 13, 10], ⟨349, true, (315427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 26, 103, 21, 102, 25, 77], ⟨169, true, (96163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [73, 85, 46, 22, 38, 1, 81], ⟨469, true, (168981/1000000)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (168981/1000000)⟩, ⟨169, true, (96163/1000000)⟩, ⟨349, true, (315427/1000000)⟩, ⟨289, true, (77769/200000)⟩, ⟨128, true, (96257/250000)⟩, ⟨258, true, (185829/500000)⟩, ⟨259, true, (323013/1000000)⟩, ⟨18, true, (49551/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 19, 105, 106, 8, 43], ⟨68, true, (146681/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [73, 22, 48, 107, 112, 39, 38], ⟨236, true, (79099/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [74, 23, 49, 108, 34, 101, 6], ⟨268, true, (85551/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [71, 89, 99, 1, 9, 47, 82], ⟨569, true, (138707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [72, 90, 100, 2, 7, 33, 81], ⟨689, true, (142079/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [69, 86, 98, 105, 115, 14, 48], ⟨57, true, (88421/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [70, 87, 99, 106, 114, 112, 5], ⟨67, true, (25141/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [70, 27, 103, 104, 45, 99, 98], ⟨346, true, (313429/1000000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (313429/1000000)⟩, ⟨67, true, (25141/250000)⟩, ⟨57, true, (88421/250000)⟩, ⟨689, true, (142079/1000000)⟩, ⟨569, true, (138707/1000000)⟩, ⟨268, true, (85551/500000)⟩, ⟨236, true, (79099/500000)⟩, ⟨68, true, (146681/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨346, true, (313429/1000000)⟩, ⟨67, true, (25141/250000)⟩, ⟨57, true, (88421/250000)⟩, ⟨689, true, (142079/1000000)⟩, ⟨569, true, (138707/1000000)⟩, ⟨268, true, (85551/500000)⟩, ⟨236, true, (79099/500000)⟩, ⟨68, true, (146681/1000000)⟩, ⟨469, true, (168981/1000000)⟩, ⟨169, true, (96163/1000000)⟩, ⟨258, true, (185829/500000)⟩, ⟨259, true, (323013/1000000)⟩, ⟨18, true, (49551/125000)⟩, ⟨45, true, (48507/125000)⟩, ⟨34, true, (7969/20000)⟩, ⟨168, true, (16243/125000)⟩, ⟨47, true, (61291/500000)⟩, ⟨246, true, (76471/500000)⟩, ⟨567, true, (39827/250000)⟩, ⟨36, true, (13483/100000)⟩, ⟨369, true, (107723/1000000)⟩, ⟨38, true, (115993/1000000)⟩, ⟨468, true, (285333/1000000)⟩, ⟨123, true, (330111/1000000)⟩, ⟨234, true, (39753/125000)⟩, ⟨58, true, (174989/250000)⟩, ⟨467, true, (99333/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨137, true, (209467/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16260739928881/62750000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 18, 20, 22, 23, 26, 31, 32, 34, 41, 45, 46, 51, 56, 60, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [32, 3, 64, 5, 79, 12, 74], ⟨16, true, (15649/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [32, 55, 59, 61, 15, 78], ⟨37, true, (183521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [33, 56, 60, 62, 25, 73, 70], ⟨127, true, (371257/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [31, 50, 54, 29, 27, 9, 75], ⟨237, true, (138271/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [31, 51, 52, 22, 29, 11], ⟨78, true, (127631/1000000)⟩⟩, ⟨.polynomial 40, [16, 43], ⟨359, true, (191511/1000000)⟩⟩, ⟨.polynomial 41, [7, 53], ⟨58, true, (350207/500000)⟩⟩, ⟨.polynomial 42, [5, 23, 67], ⟨34, true, (399103/1000000)⟩⟩]
def state14 : List Endpoint := [⟨34, true, (399103/1000000)⟩, ⟨58, true, (350207/500000)⟩, ⟨359, true, (191511/1000000)⟩, ⟨78, true, (127631/1000000)⟩, ⟨237, true, (138271/1000000)⟩, ⟨127, true, (371257/1000000)⟩, ⟨37, true, (183521/1000000)⟩, ⟨16, true, (15649/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [27, 7, 64], ⟨13, true, (176511/500000)⟩⟩, ⟨.polynomial 44, [25, 4, 60], ⟨48, true, (343213/1000000)⟩⟩, ⟨.polynomial 45, [86, 83, 18], ⟨49, true, (354981/1000000)⟩⟩, ⟨.polynomial 59, [10, 18, 26], ⟨18, true, (401817/1000000)⟩⟩, ⟨.polynomial 46, [8, 82, 72], ⟨234, true, (324271/1000000)⟩⟩, ⟨.polynomial 47, [19, 79, 69], ⟨123, true, (172099/500000)⟩⟩, ⟨.polynomial 48, [20, 78, 34], ⟨239, true, (358921/1000000)⟩⟩, ⟨.polynomial 49, [32, 79, 23], ⟨249, true, (414923/1000000)⟩⟩]
def state15 : List Endpoint := [⟨249, true, (414923/1000000)⟩, ⟨239, true, (358921/1000000)⟩, ⟨123, true, (172099/500000)⟩, ⟨234, true, (324271/1000000)⟩, ⟨18, true, (401817/1000000)⟩, ⟨49, true, (354981/1000000)⟩, ⟨48, true, (343213/1000000)⟩, ⟨13, true, (176511/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 50, [83, 80, 20], ⟨259, true, (324707/1000000)⟩⟩, ⟨.polynomial 60, [22, 81, 20], ⟨289, true, (406181/1000000)⟩⟩, ⟨.polynomial 1, [99, 11, 98, 39, 64], ⟨28, true, (111239/1000000)⟩⟩, ⟨.polynomial 3, [95, 12, 9, 94, 63], ⟨68, true, (73377/500000)⟩⟩, ⟨.polynomial 4, [12, 78, 97, 80, 51], ⟨37, true, (3673/20000)⟩⟩, ⟨.polynomial 7, [93, 15, 6, 78, 61], ⟨389, true, (156641/1000000)⟩⟩, ⟨.polynomial 52, [84, 78, 22, 81, 52], ⟨356, true, (21901/100000)⟩⟩, ⟨.polynomial 11, [14, 72, 97, 82, 65], ⟨139, true, (124381/1000000)⟩⟩]
def state16 : List Endpoint := [⟨139, true, (124381/1000000)⟩, ⟨356, true, (21901/100000)⟩, ⟨389, true, (156641/1000000)⟩, ⟨37, true, (3673/20000)⟩, ⟨68, true, (73377/500000)⟩, ⟨28, true, (111239/1000000)⟩, ⟨289, true, (406181/1000000)⟩, ⟨259, true, (324707/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 61, [12, 73, 98, 74, 66], ⟨189, true, (18627/200000)⟩⟩, ⟨.polynomial 13, [6, 82, 18, 97, 58], ⟨38, true, (116387/1000000)⟩⟩, ⟨.polynomial 14, [19, 73, 6, 74, 53], ⟨78, true, (127711/1000000)⟩⟩, ⟨.polynomial 53, [83, 16, 36, 19, 3, 103, 70], ⟨369, true, (110173/1000000)⟩⟩, ⟨.polynomial 54, [15, 27, 89, 106, 14, 104, 64], ⟨36, true, (139037/1000000)⟩⟩, ⟨.polynomial 16, [91, 26, 84, 25, 88, 99, 59], ⟨257, true, (9693/50000)⟩⟩, ⟨.polynomial 55, [91, 94, 86, 14, 30, 95, 68], ⟨146, true, (1243/8000)⟩⟩, ⟨.polynomial 17, [90, 95, 87, 14, 8, 96, 69], ⟨156, true, (132571/1000000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (132571/1000000)⟩, ⟨146, true, (1243/8000)⟩, ⟨257, true, (9693/50000)⟩, ⟨36, true, (139037/1000000)⟩, ⟨369, true, (110173/1000000)⟩, ⟨78, true, (127711/1000000)⟩, ⟨38, true, (116387/1000000)⟩, ⟨189, true, (18627/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [45, 88, 107, 93, 108, 91, 77], ⟨456, true, (101977/500000)⟩⟩, ⟨.polynomial 21, [108, 62, 34, 92, 35, 89, 78], ⟨567, true, (160061/1000000)⟩⟩, ⟨.polynomial 24, [87, 30, 17, 94, 18, 92, 71], ⟨379, true, (123449/1000000)⟩⟩, ⟨.polynomial 25, [115, 57, 45, 111, 16, 2, 76], ⟨246, true, (9759/62500)⟩⟩, ⟨.polynomial 26, [116, 87, 29, 106, 17, 90, 69], ⟨47, true, (30687/250000)⟩⟩, ⟨.polynomial 62, [96, 107, 105, 97, 23, 91, 77], ⟨147, true, (74877/500000)⟩⟩, ⟨.polynomial 56, [32, 108, 21, 98, 23, 92, 78], ⟨479, true, (54043/500000)⟩⟩, ⟨.polynomial 27, [96, 38, 32, 95, 13, 7, 85], ⟨168, true, (131771/1000000)⟩⟩]
def state18 : List Endpoint := [⟨168, true, (131771/1000000)⟩, ⟨479, true, (54043/500000)⟩, ⟨147, true, (74877/500000)⟩, ⟨47, true, (30687/250000)⟩, ⟨246, true, (9759/62500)⟩, ⟨379, true, (123449/1000000)⟩, ⟨567, true, (160061/1000000)⟩, ⟨456, true, (101977/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨168, true, (131771/1000000)⟩, ⟨479, true, (54043/500000)⟩, ⟨147, true, (74877/500000)⟩, ⟨47, true, (30687/250000)⟩, ⟨246, true, (9759/62500)⟩, ⟨379, true, (123449/1000000)⟩, ⟨567, true, (160061/1000000)⟩, ⟨456, true, (101977/500000)⟩, ⟨156, true, (132571/1000000)⟩, ⟨146, true, (1243/8000)⟩, ⟨257, true, (9693/50000)⟩, ⟨36, true, (139037/1000000)⟩, ⟨369, true, (110173/1000000)⟩, ⟨78, true, (127711/1000000)⟩, ⟨38, true, (116387/1000000)⟩, ⟨189, true, (18627/200000)⟩, ⟨139, true, (124381/1000000)⟩, ⟨356, true, (21901/100000)⟩, ⟨389, true, (156641/1000000)⟩, ⟨37, true, (3673/20000)⟩, ⟨68, true, (73377/500000)⟩, ⟨28, true, (111239/1000000)⟩, ⟨289, true, (406181/1000000)⟩, ⟨259, true, (324707/1000000)⟩, ⟨123, true, (172099/500000)⟩, ⟨234, true, (324271/1000000)⟩, ⟨49, true, (354981/1000000)⟩, ⟨58, true, (350207/500000)⟩, ⟨359, true, (191511/1000000)⟩, ⟨16, true, (15649/125000)⟩, ⟨268, true, (85551/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨137, true, (209467/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16260739928881/62750000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 33, 34, 39, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [19, 3, 64], ⟨34, true, (199699/500000)⟩⟩, ⟨.polynomial 30, [81, 80, 8], ⟨45, true, (194977/500000)⟩⟩, ⟨.polynomial 31, [5, 15, 57], ⟨48, true, (343459/1000000)⟩⟩, ⟨.polynomial 32, [32, 23, 3], ⟨18, true, (403717/1000000)⟩⟩, ⟨.polynomial 37, [14, 71, 56], ⟨258, true, (18993/50000)⟩⟩, ⟨.polynomial 57, [75, 35, 5], ⟨128, true, (395873/1000000)⟩⟩, ⟨.polynomial 38, [70, 11, 7], ⟨349, true, (64907/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 24, 86, 18, 85, 23, 60], ⟨169, true, (96329/1000000)⟩⟩]
def state19 : List Endpoint := [⟨169, true, (96329/1000000)⟩, ⟨349, true, (64907/200000)⟩, ⟨128, true, (395873/1000000)⟩, ⟨258, true, (18993/50000)⟩, ⟨18, true, (403717/1000000)⟩, ⟨48, true, (343459/1000000)⟩, ⟨45, true, (194977/500000)⟩, ⟨34, true, (199699/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 68, 37, 19, 34, 1, 64], ⟨469, true, (34767/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [57, 16, 88, 89, 6, 36], ⟨68, true, (36697/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [57, 19, 39, 90, 95, 35, 34], ⟨236, true, (40619/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [58, 20, 40, 91, 32, 84, 5], ⟨268, true, (34857/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [55, 72, 82, 1, 35, 40, 65], ⟨569, true, (139531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [56, 73, 83, 2, 35, 31, 28], ⟨689, true, (29239/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [53, 69, 81, 88, 98, 12, 41], ⟨57, true, (11063/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [54, 70, 82, 89, 97, 95, 5], ⟨67, true, (100579/1000000)⟩⟩]
def state20 : List Endpoint := [⟨67, true, (100579/1000000)⟩, ⟨57, true, (11063/31250)⟩, ⟨689, true, (29239/200000)⟩, ⟨569, true, (139531/1000000)⟩, ⟨268, true, (34857/200000)⟩, ⟨236, true, (40619/250000)⟩, ⟨68, true, (36697/250000)⟩, ⟨469, true, (34767/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [54, 24, 86, 87, 41, 82, 81], ⟨346, true, (157237/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [55, 25, 87, 88, 91, 75, 19], ⟨467, true, (99387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [54, 4, 86, 6, 101, 14, 96], ⟨16, true, (7873/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [54, 77, 81, 83, 18, 100], ⟨37, true, (45927/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [55, 78, 82, 84, 44, 95, 92], ⟨127, true, (47189/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [53, 72, 76, 3, 46, 10, 97], ⟨237, true, (139913/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [53, 73, 74, 28, 49, 12], ⟨78, true, (31929/250000)⟩⟩, ⟨.polynomial 40, [46, 65], ⟨359, true, (38503/200000)⟩⟩]
def state21 : List Endpoint := [⟨359, true, (38503/200000)⟩, ⟨78, true, (31929/250000)⟩, ⟨237, true, (139913/1000000)⟩, ⟨127, true, (47189/125000)⟩, ⟨37, true, (45927/250000)⟩, ⟨16, true, (7873/62500)⟩, ⟨467, true, (99387/1000000)⟩, ⟨346, true, (157237/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [8, 75], ⟨58, true, (700429/1000000)⟩⟩, ⟨.polynomial 42, [5, 28, 89], ⟨34, true, (12483/31250)⟩⟩, ⟨.polynomial 43, [37, 7, 86], ⟨13, true, (71601/200000)⟩⟩, ⟨.polynomial 44, [30, 4, 82], ⟨48, true, (42933/125000)⟩⟩, ⟨.polynomial 45, [108, 105, 19], ⟨49, true, (71967/200000)⟩⟩, ⟨.polynomial 59, [10, 19, 29], ⟨18, true, (404527/1000000)⟩⟩, ⟨.polynomial 46, [8, 104, 94], ⟨234, true, (325913/1000000)⟩⟩, ⟨.polynomial 47, [20, 101, 91], ⟨123, true, (87119/250000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (87119/250000)⟩, ⟨234, true, (325913/1000000)⟩, ⟨18, true, (404527/1000000)⟩, ⟨49, true, (71967/200000)⟩, ⟨48, true, (42933/125000)⟩, ⟨13, true, (71601/200000)⟩, ⟨34, true, (12483/31250)⟩, ⟨58, true, (700429/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨123, true, (87119/250000)⟩, ⟨234, true, (325913/1000000)⟩, ⟨18, true, (404527/1000000)⟩, ⟨49, true, (71967/200000)⟩, ⟨48, true, (42933/125000)⟩, ⟨13, true, (71601/200000)⟩, ⟨34, true, (12483/31250)⟩, ⟨58, true, (700429/1000000)⟩, ⟨359, true, (38503/200000)⟩, ⟨237, true, (139913/1000000)⟩, ⟨127, true, (47189/125000)⟩, ⟨16, true, (7873/62500)⟩, ⟨467, true, (99387/1000000)⟩, ⟨346, true, (157237/500000)⟩, ⟨67, true, (100579/1000000)⟩, ⟨57, true, (11063/31250)⟩, ⟨689, true, (29239/200000)⟩, ⟨569, true, (139531/1000000)⟩, ⟨268, true, (34857/200000)⟩, ⟨236, true, (40619/250000)⟩, ⟨469, true, (34767/200000)⟩, ⟨169, true, (96329/1000000)⟩, ⟨258, true, (18993/50000)⟩, ⟨45, true, (194977/500000)⟩, ⟨246, true, (9759/62500)⟩, ⟨369, true, (110173/1000000)⟩, ⟨38, true, (116387/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨137, true, (209467/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16260739928881/62750000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 30, 36, 44, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 48, [19, 64, 25], ⟨239, true, (365649/1000000)⟩⟩, ⟨.polynomial 49, [25, 65, 21], ⟨249, true, (422979/1000000)⟩⟩, ⟨.polynomial 50, [69, 66, 19], ⟨259, true, (325531/1000000)⟩⟩, ⟨.polynomial 60, [21, 67, 19], ⟨289, true, (10337/25000)⟩⟩, ⟨.polynomial 51, [16, 55, 51], ⟨468, true, (285387/1000000)⟩⟩, ⟨.polynomial 1, [86, 12, 85, 31, 51], ⟨28, true, (55683/500000)⟩⟩, ⟨.polynomial 3, [82, 13, 10, 81, 50], ⟨68, true, (146791/1000000)⟩⟩, ⟨.polynomial 4, [13, 65, 84, 67, 38], ⟨37, true, (183719/1000000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (183719/1000000)⟩, ⟨68, true, (146791/1000000)⟩, ⟨28, true, (55683/500000)⟩, ⟨468, true, (285387/1000000)⟩, ⟨289, true, (10337/25000)⟩, ⟨259, true, (325531/1000000)⟩, ⟨249, true, (422979/1000000)⟩, ⟨239, true, (365649/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 7, [80, 16, 7, 65, 48], ⟨389, true, (79629/500000)⟩⟩, ⟨.polynomial 52, [71, 65, 22, 68, 39], ⟨356, true, (219641/1000000)⟩⟩, ⟨.polynomial 11, [15, 59, 84, 69, 52], ⟨139, true, (125083/1000000)⟩⟩, ⟨.polynomial 61, [13, 60, 85, 61, 53], ⟨189, true, (93517/1000000)⟩⟩, ⟨.polynomial 13, [6, 69, 19, 84, 45], ⟨38, true, (116431/1000000)⟩⟩, ⟨.polynomial 14, [20, 60, 6, 61, 40], ⟨78, true, (63859/500000)⟩⟩, ⟨.polynomial 53, [70, 17, 35, 20, 3, 90, 57], ⟨369, true, (110993/1000000)⟩⟩, ⟨.polynomial 54, [16, 26, 76, 93, 15, 91, 51], ⟨36, true, (70007/500000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (70007/500000)⟩, ⟨369, true, (110993/1000000)⟩, ⟨78, true, (63859/500000)⟩, ⟨38, true, (116431/1000000)⟩, ⟨189, true, (93517/1000000)⟩, ⟨139, true, (125083/1000000)⟩, ⟨356, true, (219641/1000000)⟩, ⟨389, true, (79629/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 16, [78, 26, 71, 25, 75, 86, 46], ⟨257, true, (98041/500000)⟩⟩, ⟨.polynomial 55, [78, 81, 73, 15, 30, 82, 55], ⟨146, true, (156499/1000000)⟩⟩, ⟨.polynomial 17, [77, 82, 74, 15, 8, 83, 56], ⟨156, true, (132751/1000000)⟩⟩, ⟨.polynomial 20, [42, 75, 94, 80, 95, 78, 64], ⟨456, true, (102111/500000)⟩⟩, ⟨.polynomial 21, [95, 49, 34, 79, 35, 76, 65], ⟨567, true, (4003/25000)⟩⟩, ⟨.polynomial 24, [74, 30, 18, 81, 19, 79, 58], ⟨379, true, (124929/1000000)⟩⟩, ⟨.polynomial 25, [102, 17, 44, 98, 16, 2, 63], ⟨246, true, (31419/200000)⟩⟩, ⟨.polynomial 26, [103, 74, 30, 93, 17, 77, 56], ⟨47, true, (30691/250000)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (30691/250000)⟩, ⟨246, true, (31419/200000)⟩, ⟨379, true, (124929/1000000)⟩, ⟨567, true, (4003/25000)⟩, ⟨456, true, (102111/500000)⟩, ⟨156, true, (132751/1000000)⟩, ⟨146, true, (156499/1000000)⟩, ⟨257, true, (98041/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [83, 94, 92, 84, 24, 78, 64], ⟨147, true, (75141/500000)⟩⟩, ⟨.polynomial 56, [33, 95, 22, 85, 24, 79, 65], ⟨479, true, (109143/1000000)⟩⟩, ⟨.polynomial 27, [83, 37, 33, 82, 13, 7, 72], ⟨168, true, (2641/20000)⟩⟩, ⟨.polynomial 29, [19, 3, 87], ⟨34, true, (399483/1000000)⟩⟩, ⟨.polynomial 30, [104, 103, 8], ⟨45, true, (195111/500000)⟩⟩, ⟨.polynomial 31, [5, 15, 80], ⟨48, true, (171741/500000)⟩⟩, ⟨.polynomial 32, [41, 23, 3], ⟨18, true, (404809/1000000)⟩⟩, ⟨.polynomial 37, [14, 94, 79], ⟨258, true, (191041/500000)⟩⟩]
def state26 : List Endpoint := [⟨258, true, (191041/500000)⟩, ⟨18, true, (404809/1000000)⟩, ⟨48, true, (171741/500000)⟩, ⟨45, true, (195111/500000)⟩, ⟨34, true, (399483/1000000)⟩, ⟨168, true, (2641/20000)⟩, ⟨479, true, (109143/1000000)⟩, ⟨147, true, (75141/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 57, [98, 50, 5], ⟨128, true, (79867/200000)⟩⟩, ⟨.polynomial 38, [93, 11, 7], ⟨349, true, (10221/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 24, 109, 18, 108, 23, 83], ⟨169, true, (24101/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [80, 91, 46, 19, 38, 1, 87], ⟨469, true, (7011/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [80, 16, 111, 112, 6, 43], ⟨68, true, (73397/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [80, 19, 48, 113, 118, 38, 37], ⟨236, true, (163517/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [81, 20, 49, 114, 32, 107, 5], ⟨268, true, (2734/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [78, 95, 105, 1, 36, 47, 88], ⟨569, true, (139789/1000000)⟩⟩]
def state27 : List Endpoint := [⟨569, true, (139789/1000000)⟩, ⟨268, true, (2734/15625)⟩, ⟨236, true, (163517/1000000)⟩, ⟨68, true, (73397/500000)⟩, ⟨469, true, (7011/40000)⟩, ⟨169, true, (24101/250000)⟩, ⟨349, true, (10221/31250)⟩, ⟨128, true, (79867/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨569, true, (139789/1000000)⟩, ⟨268, true, (2734/15625)⟩, ⟨236, true, (163517/1000000)⟩, ⟨68, true, (73397/500000)⟩, ⟨469, true, (7011/40000)⟩, ⟨169, true, (24101/250000)⟩, ⟨258, true, (191041/500000)⟩, ⟨18, true, (404809/1000000)⟩, ⟨45, true, (195111/500000)⟩, ⟨34, true, (399483/1000000)⟩, ⟨168, true, (2641/20000)⟩, ⟨147, true, (75141/500000)⟩, ⟨47, true, (30691/250000)⟩, ⟨246, true, (31419/200000)⟩, ⟨567, true, (4003/25000)⟩, ⟨156, true, (132751/1000000)⟩, ⟨36, true, (70007/500000)⟩, ⟨369, true, (110993/1000000)⟩, ⟨38, true, (116431/1000000)⟩, ⟨189, true, (93517/1000000)⟩, ⟨389, true, (79629/500000)⟩, ⟨289, true, (10337/25000)⟩, ⟨259, true, (325531/1000000)⟩, ⟨123, true, (87119/250000)⟩, ⟨234, true, (325913/1000000)⟩, ⟨58, true, (700429/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16260739928881/62750000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 15, 16, 17, 19, 21, 24, 25, 27, 28, 31, 36, 37, 40, 41, 47, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [37, 53, 63, 2, 21, 20, 19], ⟨689, true, (147867/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [34, 49, 61, 68, 76, 74, 4], ⟨67, true, (5029/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [34, 17, 65, 66, 26, 61, 60], ⟨346, true, (78687/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [35, 18, 66, 67, 70, 54, 14], ⟨467, true, (49723/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [34, 3, 65, 5, 80, 11, 75], ⟨16, true, (31521/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [34, 56, 60, 62, 14, 79], ⟨37, true, (7349/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [35, 57, 61, 63, 29, 74, 71], ⟨127, true, (189179/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [34, 51, 55, 3, 31, 9, 76], ⟨237, true, (140331/1000000)⟩⟩]
def state28 : List Endpoint := [⟨237, true, (140331/1000000)⟩, ⟨127, true, (189179/500000)⟩, ⟨37, true, (7349/40000)⟩, ⟨16, true, (31521/250000)⟩, ⟨467, true, (49723/500000)⟩, ⟨346, true, (78687/250000)⟩, ⟨67, true, (5029/50000)⟩, ⟨689, true, (147867/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [34, 52, 53, 22, 33, 11], ⟨78, true, (127719/1000000)⟩⟩, ⟨.polynomial 40, [31, 45], ⟨359, true, (48251/250000)⟩⟩, ⟨.polynomial 41, [8, 54], ⟨58, true, (70043/100000)⟩⟩, ⟨.polynomial 42, [5, 23, 68], ⟨34, true, (399489/1000000)⟩⟩, ⟨.polynomial 43, [28, 7, 65], ⟨13, true, (179549/500000)⟩⟩, ⟨.polynomial 45, [86, 83, 17], ⟨49, true, (14451/40000)⟩⟩, ⟨.polynomial 59, [9, 17, 24], ⟨18, true, (6327/15625)⟩⟩, ⟨.polynomial 46, [7, 82, 72], ⟨234, true, (326331/1000000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (326331/1000000)⟩, ⟨18, true, (6327/15625)⟩, ⟨49, true, (14451/40000)⟩, ⟨13, true, (179549/500000)⟩, ⟨34, true, (399489/1000000)⟩, ⟨58, true, (70043/100000)⟩, ⟨359, true, (48251/250000)⟩, ⟨78, true, (127719/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 47, [18, 79, 69], ⟨123, true, (349517/1000000)⟩⟩, ⟨.polynomial 48, [19, 78, 34], ⟨239, true, (36751/100000)⟩⟩, ⟨.polynomial 49, [31, 79, 22], ⟨249, true, (42537/100000)⟩⟩, ⟨.polynomial 50, [83, 80, 19], ⟨259, true, (325789/1000000)⟩⟩, ⟨.polynomial 60, [21, 81, 19], ⟨289, true, (415843/1000000)⟩⟩, ⟨.polynomial 51, [17, 69, 65], ⟨468, true, (142723/500000)⟩⟩, ⟨.polynomial 1, [100, 11, 99, 40, 65], ⟨28, true, (5569/50000)⟩⟩, ⟨.polynomial 4, [11, 78, 97, 80, 52], ⟨37, true, (91863/500000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (91863/500000)⟩, ⟨28, true, (5569/50000)⟩, ⟨468, true, (142723/500000)⟩, ⟨289, true, (415843/1000000)⟩, ⟨259, true, (325789/1000000)⟩, ⟨249, true, (42537/100000)⟩, ⟨239, true, (36751/100000)⟩, ⟨123, true, (349517/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [93, 14, 6, 78, 62], ⟨389, true, (20001/125000)⟩⟩, ⟨.polynomial 52, [84, 78, 22, 81, 53], ⟨356, true, (219807/1000000)⟩⟩, ⟨.polynomial 11, [13, 72, 97, 82, 66], ⟨139, true, (125237/1000000)⟩⟩, ⟨.polynomial 61, [12, 73, 98, 74, 67], ⟨189, true, (46787/500000)⟩⟩, ⟨.polynomial 13, [5, 82, 17, 97, 59], ⟨38, true, (29109/250000)⟩⟩, ⟨.polynomial 53, [82, 15, 34, 17, 2, 102, 70], ⟨369, true, (55617/500000)⟩⟩, ⟨.polynomial 54, [14, 25, 88, 105, 13, 103, 64], ⟨36, true, (35057/250000)⟩⟩, ⟨.polynomial 16, [90, 24, 83, 23, 87, 98, 59], ⟨257, true, (19641/100000)⟩⟩]
def state31 : List Endpoint := [⟨257, true, (19641/100000)⟩, ⟨36, true, (35057/250000)⟩, ⟨369, true, (55617/500000)⟩, ⟨38, true, (29109/250000)⟩, ⟨189, true, (46787/500000)⟩, ⟨139, true, (125237/1000000)⟩, ⟨356, true, (219807/1000000)⟩, ⟨389, true, (20001/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 55, [90, 93, 85, 13, 29, 94, 68], ⟨146, true, (156829/1000000)⟩⟩, ⟨.polynomial 17, [89, 94, 86, 13, 7, 95, 69], ⟨156, true, (33201/250000)⟩⟩, ⟨.polynomial 20, [42, 87, 106, 92, 107, 90, 76], ⟨456, true, (204259/1000000)⟩⟩, ⟨.polynomial 24, [85, 27, 15, 92, 16, 90, 70], ⟨379, true, (1567/12500)⟩⟩, ⟨.polynomial 25, [113, 14, 42, 109, 13, 1, 75], ⟨246, true, (78679/500000)⟩⟩, ⟨.polynomial 26, [114, 85, 26, 104, 14, 88, 68], ⟨47, true, (61383/500000)⟩⟩, ⟨.polynomial 62, [94, 105, 103, 95, 21, 89, 76], ⟨147, true, (150411/1000000)⟩⟩, ⟨.polynomial 56, [29, 106, 19, 96, 21, 90, 77], ⟨479, true, (21893/200000)⟩⟩]
def state32 : List Endpoint := [⟨479, true, (21893/200000)⟩, ⟨147, true, (150411/1000000)⟩, ⟨47, true, (61383/500000)⟩, ⟨246, true, (78679/500000)⟩, ⟨379, true, (1567/12500)⟩, ⟨456, true, (204259/1000000)⟩, ⟨156, true, (33201/250000)⟩, ⟨146, true, (156829/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨479, true, (21893/200000)⟩, ⟨147, true, (150411/1000000)⟩, ⟨47, true, (61383/500000)⟩, ⟨246, true, (78679/500000)⟩, ⟨379, true, (1567/12500)⟩, ⟨456, true, (204259/1000000)⟩, ⟨156, true, (33201/250000)⟩, ⟨146, true, (156829/1000000)⟩, ⟨257, true, (19641/100000)⟩, ⟨36, true, (35057/250000)⟩, ⟨369, true, (55617/500000)⟩, ⟨38, true, (29109/250000)⟩, ⟨189, true, (46787/500000)⟩, ⟨139, true, (125237/1000000)⟩, ⟨356, true, (219807/1000000)⟩, ⟨389, true, (20001/125000)⟩, ⟨37, true, (91863/500000)⟩, ⟨28, true, (5569/50000)⟩, ⟨289, true, (415843/1000000)⟩, ⟨259, true, (325789/1000000)⟩, ⟨123, true, (349517/1000000)⟩, ⟨234, true, (326331/1000000)⟩, ⟨49, true, (14451/40000)⟩, ⟨58, true, (70043/100000)⟩, ⟨359, true, (48251/250000)⟩, ⟨78, true, (127719/1000000)⟩, ⟨16, true, (31521/250000)⟩, ⟨67, true, (5029/50000)⟩, ⟨268, true, (2734/15625)⟩, ⟨68, true, (73397/500000)⟩, ⟨468, false, (298097/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16260739928881/62750000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 26, 29, 30, 31, 35, 38, 41, 43, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 27, [55, 26, 23, 54, 11, 6, 44], ⟨168, true, (26419/200000)⟩⟩, ⟨.polynomial 29, [17, 3, 59], ⟨34, true, (99873/250000)⟩⟩, ⟨.polynomial 30, [76, 75, 7], ⟨45, true, (390259/1000000)⟩⟩, ⟨.polynomial 31, [5, 28, 52], ⟨48, true, (68697/200000)⟩⟩, ⟨.polynomial 32, [30, 33, 3], ⟨18, true, (404973/1000000)⟩⟩, ⟨.polynomial 37, [13, 66, 51], ⟨258, true, (38241/100000)⟩⟩, ⟨.polynomial 57, [70, 34, 5], ⟨128, true, (400071/1000000)⟩⟩, ⟨.polynomial 38, [65, 11, 7], ⟨349, true, (13113/40000)⟩⟩]
def state33 : List Endpoint := [⟨349, true, (13113/40000)⟩, ⟨128, true, (400071/1000000)⟩, ⟨258, true, (38241/100000)⟩, ⟨18, true, (404973/1000000)⟩, ⟨48, true, (68697/200000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨34, true, (99873/250000)⟩, ⟨168, true, (26419/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 22, 81, 17, 80, 21, 55], ⟨169, true, (4821/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [52, 63, 35, 18, 31, 1, 59], ⟨469, true, (175663/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [52, 17, 36, 84, 89, 31, 30], ⟨236, true, (163751/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [53, 18, 37, 85, 28, 78, 4], ⟨268, true, (87551/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [50, 66, 76, 1, 31, 36, 59], ⟨569, true, (69947/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [51, 67, 77, 2, 31, 28, 25], ⟨689, true, (74173/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [48, 20, 78, 79, 35, 74, 73], ⟨346, true, (157409/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [49, 21, 79, 80, 83, 67, 16], ⟨467, true, (99461/1000000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (99461/1000000)⟩, ⟨346, true, (157409/500000)⟩, ⟨689, true, (74173/500000)⟩, ⟨569, true, (69947/500000)⟩, ⟨268, true, (87551/500000)⟩, ⟨236, true, (163751/1000000)⟩, ⟨469, true, (175663/1000000)⟩, ⟨169, true, (4821/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [49, 2, 78, 4, 93, 11, 88], ⟨16, true, (126101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [49, 69, 73, 75, 15, 92], ⟨37, true, (183727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [50, 70, 74, 76, 38, 87, 84], ⟨127, true, (378563/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [49, 64, 68, 3, 40, 8, 89], ⟨237, true, (140433/1000000)⟩⟩, ⟨.polynomial 40, [39, 57], ⟨359, true, (193157/1000000)⟩⟩, ⟨.polynomial 42, [3, 23, 79], ⟨34, true, (399493/1000000)⟩⟩, ⟨.polynomial 43, [31, 5, 76], ⟨13, true, (359329/1000000)⟩⟩, ⟨.polynomial 45, [97, 94, 13], ⟨49, true, (361663/1000000)⟩⟩]
def state35 : List Endpoint := [⟨49, true, (361663/1000000)⟩, ⟨13, true, (359329/1000000)⟩, ⟨34, true, (399493/1000000)⟩, ⟨359, true, (193157/1000000)⟩, ⟨237, true, (140433/1000000)⟩, ⟨127, true, (378563/1000000)⟩, ⟨37, true, (183727/1000000)⟩, ⟨16, true, (126101/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 59, [7, 53, 23], ⟨18, true, (40499/100000)⟩⟩, ⟨.polynomial 46, [5, 93, 83], ⟨234, true, (326433/1000000)⟩⟩, ⟨.polynomial 47, [15, 90, 80], ⟨123, true, (349751/1000000)⟩⟩, ⟨.polynomial 48, [16, 89, 37], ⟨239, true, (73597/200000)⟩⟩, ⟨.polynomial 49, [31, 90, 18], ⟨249, true, (426021/1000000)⟩⟩, ⟨.polynomial 50, [94, 91, 16], ⟨259, true, (162947/500000)⟩⟩, ⟨.polynomial 60, [18, 92, 16], ⟨289, true, (6507/15625)⟩⟩, ⟨.polynomial 51, [15, 80, 76], ⟨468, true, (285461/1000000)⟩⟩]
def state36 : List Endpoint := [⟨468, true, (285461/1000000)⟩, ⟨289, true, (6507/15625)⟩, ⟨259, true, (162947/500000)⟩, ⟨249, true, (426021/1000000)⟩, ⟨239, true, (73597/200000)⟩, ⟨123, true, (349751/1000000)⟩, ⟨234, true, (326433/1000000)⟩, ⟨18, true, (40499/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨468, true, (285461/1000000)⟩, ⟨289, true, (6507/15625)⟩, ⟨259, true, (162947/500000)⟩, ⟨249, true, (426021/1000000)⟩, ⟨239, true, (73597/200000)⟩, ⟨123, true, (349751/1000000)⟩, ⟨234, true, (326433/1000000)⟩, ⟨18, true, (40499/100000)⟩, ⟨49, true, (361663/1000000)⟩, ⟨13, true, (359329/1000000)⟩, ⟨34, true, (399493/1000000)⟩, ⟨359, true, (193157/1000000)⟩, ⟨237, true, (140433/1000000)⟩, ⟨127, true, (378563/1000000)⟩, ⟨16, true, (126101/1000000)⟩, ⟨346, true, (157409/500000)⟩, ⟨268, true, (87551/500000)⟩, ⟨169, true, (4821/50000)⟩, ⟨258, true, (38241/100000)⟩, ⟨48, true, (68697/200000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨38, true, (29109/250000)⟩, ⟨58, true, (70043/100000)⟩, ⟨78, true, (127719/1000000)⟩, ⟨67, true, (5029/50000)⟩, ⟨68, true, (73397/500000)⟩, ⟨468, false, (298097/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16260739928881/62750000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 23, 26, 28, 29, 43, 55, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 1, [74, 22, 73, 21, 40], ⟨28, true, (111381/1000000)⟩⟩, ⟨.polynomial 7, [67, 12, 5, 52, 36], ⟨389, true, (160203/1000000)⟩⟩, ⟨.polynomial 52, [58, 52, 17, 55, 29], ⟨356, true, (219849/1000000)⟩⟩, ⟨.polynomial 11, [12, 46, 71, 56, 40], ⟨139, true, (12527/100000)⟩⟩, ⟨.polynomial 61, [11, 47, 72, 48, 41], ⟨189, true, (46791/500000)⟩⟩, ⟨.polynomial 53, [55, 13, 22, 15, 1, 75, 43], ⟨369, true, (22259/200000)⟩⟩, ⟨.polynomial 54, [12, 20, 61, 77, 11, 76, 37], ⟨36, true, (70137/500000)⟩⟩, ⟨.polynomial 16, [63, 20, 56, 19, 60, 71, 34], ⟨257, true, (19649/100000)⟩⟩]
def state37 : List Endpoint := [⟨257, true, (19649/100000)⟩, ⟨36, true, (70137/500000)⟩, ⟨369, true, (22259/200000)⟩, ⟨189, true, (46791/500000)⟩, ⟨139, true, (12527/100000)⟩, ⟨356, true, (219849/1000000)⟩, ⟨389, true, (160203/1000000)⟩, ⟨28, true, (111381/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 55, [63, 66, 58, 11, 23, 67, 41], ⟨146, true, (78459/500000)⟩⟩, ⟨.polynomial 17, [62, 67, 59, 11, 6, 68, 42], ⟨156, true, (66411/500000)⟩⟩, ⟨.polynomial 20, [30, 60, 79, 65, 80, 63, 49], ⟨456, true, (40853/200000)⟩⟩, ⟨.polynomial 24, [58, 23, 13, 65, 14, 63, 43], ⟨379, true, (125481/1000000)⟩⟩, ⟨.polynomial 25, [85, 12, 30, 82, 11, 1, 48], ⟨246, true, (78699/500000)⟩⟩, ⟨.polynomial 62, [66, 77, 75, 67, 18, 61, 48], ⟨147, true, (3761/25000)⟩⟩, ⟨.polynomial 56, [25, 78, 16, 68, 18, 62, 49], ⟨479, true, (21911/200000)⟩⟩, ⟨.polynomial 27, [66, 29, 37, 65, 36, 5, 55], ⟨168, true, (66051/500000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (66051/500000)⟩, ⟨479, true, (21911/200000)⟩, ⟨147, true, (3761/25000)⟩, ⟨246, true, (78699/500000)⟩, ⟨379, true, (125481/1000000)⟩, ⟨456, true, (40853/200000)⟩, ⟨156, true, (66411/500000)⟩, ⟨146, true, (78459/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [86, 85, 5], ⟨45, true, (78053/200000)⟩⟩, ⟨.polynomial 32, [31, 42, 1], ⟨18, true, (404997/1000000)⟩⟩, ⟨.polynomial 37, [10, 75, 60], ⟨258, true, (38249/100000)⟩⟩, ⟨.polynomial 57, [79, 35, 3], ⟨128, true, (100051/250000)⟩⟩, ⟨.polynomial 38, [74, 8, 5], ⟨349, true, (82009/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 18, 90, 14, 89, 17, 64], ⟨169, true, (96423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [61, 72, 36, 15, 30, 1, 68], ⟨469, true, (43941/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [61, 14, 37, 93, 97, 29, 28], ⟨236, true, (163803/1000000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (163803/1000000)⟩, ⟨469, true, (43941/250000)⟩, ⟨169, true, (96423/1000000)⟩, ⟨349, true, (82009/250000)⟩, ⟨128, true, (100051/250000)⟩, ⟨258, true, (38249/100000)⟩, ⟨18, true, (404997/1000000)⟩, ⟨45, true, (78053/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [62, 15, 38, 94, 23, 87, 4], ⟨268, true, (175123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [59, 75, 85, 1, 27, 36, 68], ⟨569, true, (13993/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [60, 76, 86, 2, 27, 24, 21], ⟨689, true, (29693/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [57, 17, 87, 88, 33, 83, 82], ⟨346, true, (78709/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [58, 18, 88, 89, 92, 76, 14], ⟨467, true, (12433/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [58, 2, 87, 4, 101, 11, 97], ⟨16, true, (15763/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [58, 78, 82, 84, 35, 95, 92], ⟨127, true, (37861/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [57, 72, 76, 2, 37, 7, 97], ⟨237, true, (140457/1000000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (140457/1000000)⟩, ⟨127, true, (37861/100000)⟩, ⟨16, true, (15763/125000)⟩, ⟨467, true, (12433/125000)⟩, ⟨346, true, (78709/250000)⟩, ⟨689, true, (29693/200000)⟩, ⟨569, true, (13993/100000)⟩, ⟨268, true, (175123/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨237, true, (140457/1000000)⟩, ⟨127, true, (37861/100000)⟩, ⟨16, true, (15763/125000)⟩, ⟨467, true, (12433/125000)⟩, ⟨346, true, (78709/250000)⟩, ⟨569, true, (13993/100000)⟩, ⟨236, true, (163803/1000000)⟩, ⟨469, true, (43941/250000)⟩, ⟨169, true, (96423/1000000)⟩, ⟨258, true, (38249/100000)⟩, ⟨45, true, (78053/200000)⟩, ⟨246, true, (78699/500000)⟩, ⟨36, true, (70137/500000)⟩, ⟨369, true, (22259/200000)⟩, ⟨28, true, (111381/1000000)⟩, ⟨259, true, (162947/500000)⟩, ⟨34, true, (399493/1000000)⟩, ⟨48, true, (68697/200000)⟩, ⟨58, true, (70043/100000)⟩, ⟨78, true, (127719/1000000)⟩, ⟨67, true, (5029/50000)⟩, ⟨68, true, (73397/500000)⟩, ⟨468, false, (298097/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 6, 8, 9, 10, 13, 15, 19, 25, 26, 31, 34, 42, 51, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 105, 106] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 40, [15, 28], ⟨359, true, (193219/1000000)⟩⟩, ⟨.polynomial 43, [13, 3, 44], ⟨13, true, (179689/500000)⟩⟩, ⟨.polynomial 45, [63, 60, 9], ⟨49, true, (90441/250000)⟩⟩, ⟨.polynomial 46, [3, 59, 50], ⟨234, true, (326457/1000000)⟩⟩, ⟨.polynomial 47, [10, 57, 47], ⟨123, true, (349803/1000000)⟩⟩, ⟨.polynomial 48, [11, 56, 18], ⟨239, true, (184049/500000)⟩⟩, ⟨.polynomial 49, [17, 57, 13], ⟨249, true, (213081/500000)⟩⟩, ⟨.polynomial 50, [61, 58, 12], ⟨259, true, (32593/100000)⟩⟩]
def state41 : List Endpoint := [⟨259, true, (32593/100000)⟩, ⟨249, true, (213081/500000)⟩, ⟨239, true, (184049/500000)⟩, ⟨123, true, (349803/1000000)⟩, ⟨234, true, (326457/1000000)⟩, ⟨49, true, (90441/250000)⟩, ⟨13, true, (179689/500000)⟩, ⟨359, true, (193219/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 51, [11, 46, 43], ⟨468, true, (35683/125000)⟩⟩, ⟨.polynomial 52, [58, 52, 13, 55, 32], ⟨356, true, (10993/50000)⟩⟩, ⟨.polynomial 11, [8, 47, 69, 56, 42], ⟨139, true, (125277/1000000)⟩⟩, ⟨.polynomial 53, [54, 8, 19, 27, 0, 72, 44], ⟨369, true, (11131/100000)⟩⟩, ⟨.polynomial 54, [8, 14, 60, 74, 7, 73, 38], ⟨36, true, (35071/250000)⟩⟩, ⟨.polynomial 16, [62, 14, 55, 13, 59, 69, 36], ⟨257, true, (49127/250000)⟩⟩, ⟨.polynomial 55, [62, 65, 57, 7, 18, 66, 42], ⟨146, true, (156937/1000000)⟩⟩, ⟨.polynomial 17, [61, 66, 58, 7, 5, 67, 43], ⟨156, true, (132827/1000000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (132827/1000000)⟩, ⟨146, true, (156937/1000000)⟩, ⟨257, true, (49127/250000)⟩, ⟨36, true, (35071/250000)⟩, ⟨369, true, (11131/100000)⟩, ⟨139, true, (125277/1000000)⟩, ⟨356, true, (10993/50000)⟩, ⟨468, true, (35683/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 20, [26, 59, 76, 64, 77, 62, 50], ⟨456, true, (102133/500000)⟩⟩, ⟨.polynomial 24, [57, 17, 9, 64, 10, 62, 44], ⟨379, true, (125509/1000000)⟩⟩, ⟨.polynomial 25, [81, 9, 27, 79, 32, 1, 49], ⟨246, true, (4919/31250)⟩⟩, ⟨.polynomial 62, [65, 75, 74, 66, 14, 60, 49], ⟨147, true, (75223/500000)⟩⟩, ⟨.polynomial 56, [19, 76, 12, 67, 14, 61, 50], ⟨479, true, (54791/500000)⟩⟩, ⟨.polynomial 37, [7, 71, 57], ⟨258, true, (95627/250000)⟩⟩, ⟨.polynomial 38, [69, 4, 1], ⟨349, true, (328091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 66, 25, 10, 20, 0, 62], ⟨469, true, (17579/100000)⟩⟩]
def state43 : List Endpoint := [⟨469, true, (17579/100000)⟩, ⟨349, true, (328091/1000000)⟩, ⟨258, true, (95627/250000)⟩, ⟨479, true, (54791/500000)⟩, ⟨147, true, (75223/500000)⟩, ⟨246, true, (4919/31250)⟩, ⟨379, true, (125509/1000000)⟩, ⟨456, true, (102133/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨469, true, (17579/100000)⟩, ⟨258, true, (95627/250000)⟩, ⟨147, true, (75223/500000)⟩, ⟨246, true, (4919/31250)⟩, ⟨456, true, (102133/500000)⟩, ⟨156, true, (132827/1000000)⟩, ⟨146, true, (156937/1000000)⟩, ⟨369, true, (11131/100000)⟩, ⟨259, true, (32593/100000)⟩, ⟨123, true, (349803/1000000)⟩, ⟨234, true, (326457/1000000)⟩, ⟨359, true, (193219/1000000)⟩, ⟨16, true, (15763/125000)⟩, ⟨28, true, (111381/1000000)⟩, ⟨48, true, (68697/200000)⟩, ⟨58, true, (70043/100000)⟩, ⟨78, true, (127719/1000000)⟩, ⟨67, true, (5029/50000)⟩, ⟨68, true, (73397/500000)⟩, ⟨468, false, (298097/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 2, 4, 5, 7, 8, 9, 12, 16, 19, 20, 23, 26, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 85, 86, 87, 88] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [29, 6, 12, 51, 54, 10, 9], ⟨236, true, (81907/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [27, 38, 47, 0, 9, 12, 33], ⟨569, true, (17493/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [24, 7, 48, 49, 12, 45, 44], ⟨346, true, (7871/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [25, 8, 49, 50, 51, 39, 5], ⟨467, true, (19893/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [23, 35, 37, 0, 14, 3, 53], ⟨237, true, (140463/1000000)⟩⟩, ⟨.polynomial 40, [13, 30], ⟨359, true, (193241/1000000)⟩⟩, ⟨.polynomial 45, [57, 56, 6], ⟨49, true, (36179/100000)⟩⟩, ⟨.polynomial 46, [2, 55, 48], ⟨234, true, (326463/1000000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (326463/1000000)⟩, ⟨49, true, (36179/100000)⟩, ⟨359, true, (193241/1000000)⟩, ⟨237, true, (140463/1000000)⟩, ⟨467, true, (19893/200000)⟩, ⟨346, true, (7871/25000)⟩, ⟨569, true, (17493/125000)⟩, ⟨236, true, (81907/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 47, [7, 54, 45], ⟨123, true, (174907/500000)⟩⟩, ⟨.polynomial 48, [8, 53, 16], ⟨239, true, (92031/250000)⟩⟩, ⟨.polynomial 49, [13, 54, 10], ⟨249, true, (213099/500000)⟩⟩, ⟨.polynomial 50, [58, 55, 9], ⟨259, true, (40743/125000)⟩⟩, ⟨.polynomial 51, [8, 45, 43], ⟨468, true, (57093/200000)⟩⟩, ⟨.polynomial 52, [56, 50, 10, 53, 33], ⟨356, true, (219863/1000000)⟩⟩, ⟨.polynomial 54, [6, 26, 56, 66, 5, 65, 37], ⟨36, true, (70143/500000)⟩⟩, ⟨.polynomial 55, [57, 59, 52, 4, 12, 60, 40], ⟨146, true, (78471/500000)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (78471/500000)⟩, ⟨36, true, (70143/500000)⟩, ⟨356, true, (219863/1000000)⟩, ⟨468, true, (57093/200000)⟩, ⟨259, true, (40743/125000)⟩, ⟨249, true, (213099/500000)⟩, ⟨239, true, (92031/250000)⟩, ⟨123, true, (174907/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 17, [56, 60, 53, 4, 2, 61, 41], ⟨156, true, (13283/100000)⟩⟩, ⟨.polynomial 24, [52, 12, 5, 58, 6, 56, 41], ⟨379, true, (125517/1000000)⟩⟩, ⟨.polynomial 25, [71, 5, 19, 69, 31, 22, 46], ⟨246, true, (15741/100000)⟩⟩, ⟨.polynomial 56, [13, 67, 7, 60, 9, 55, 46], ⟨479, true, (109589/1000000)⟩⟩, ⟨.polynomial 38, [61, 2, 0], ⟨349, true, (164053/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [51, 58, 33, 6, 14, 0, 55], ⟨469, true, (175797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [51, 6, 34, 73, 76, 14, 13], ⟨236, true, (20477/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [49, 60, 69, 0, 11, 17, 55], ⟨569, true, (139949/1000000)⟩⟩]
def state46 : List Endpoint := [⟨569, true, (139949/1000000)⟩, ⟨236, true, (20477/125000)⟩, ⟨469, true, (175797/1000000)⟩, ⟨349, true, (164053/500000)⟩, ⟨479, true, (109589/1000000)⟩, ⟨246, true, (15741/100000)⟩, ⟨379, true, (125517/1000000)⟩, ⟨156, true, (13283/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨569, true, (139949/1000000)⟩, ⟨236, true, (20477/125000)⟩, ⟨469, true, (175797/1000000)⟩, ⟨246, true, (15741/100000)⟩, ⟨156, true, (13283/100000)⟩, ⟨146, true, (78471/500000)⟩, ⟨259, true, (40743/125000)⟩, ⟨234, true, (326463/1000000)⟩, ⟨467, true, (19893/200000)⟩, ⟨16, true, (15763/125000)⟩, ⟨48, true, (68697/200000)⟩, ⟨58, true, (70043/100000)⟩, ⟨78, true, (127719/1000000)⟩, ⟨67, true, (5029/50000)⟩, ⟨68, true, (73397/500000)⟩, ⟨468, false, (298097/500000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 5, 7, 8, 12, 16, 20, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 50, 53, 55, 56, 57, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [17, 4, 34, 35, 7, 31, 30], ⟨346, true, (314841/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [17, 26, 29, 30, 27, 6, 5], ⟨167, true, (113519/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [17, 24, 26, 10, 9, 3, 39], ⟨237, true, (8779/62500)⟩⟩, ⟨.polynomial 40, [9, 22], ⟨359, true, (193249/1000000)⟩⟩, ⟨.polynomial 63, [13, 17, 2], ⟨17, true, (340203/1000000)⟩⟩, ⟨.polynomial 46, [2, 41, 34], ⟨234, true, (5101/15625)⟩⟩, ⟨.polynomial 47, [7, 40, 32], ⟨123, true, (43727/125000)⟩⟩, ⟨.polynomial 49, [10, 39, 9], ⟨249, true, (426207/1000000)⟩⟩]
def state47 : List Endpoint := [⟨249, true, (426207/1000000)⟩, ⟨123, true, (43727/125000)⟩, ⟨234, true, (5101/15625)⟩, ⟨17, true, (340203/1000000)⟩, ⟨359, true, (193249/1000000)⟩, ⟨237, true, (8779/62500)⟩, ⟨167, true, (113519/1000000)⟩, ⟨346, true, (314841/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 50, [43, 40, 8], ⟨259, true, (325949/1000000)⟩⟩, ⟨.polynomial 55, [39, 41, 35, 1, 8, 42, 28], ⟨146, true, (156943/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [31, 0, 19, 48, 50, 4, 3], ⟨236, true, (163817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [31, 37, 45, 0, 2, 7, 34], ⟨569, true, (139951/1000000)⟩⟩, ⟨.polynomial 47, [1, 46, 38], ⟨123, true, (349817/1000000)⟩⟩, ⟨.polynomial 50, [48, 45, 1], ⟨259, true, (325951/1000000)⟩⟩, ⟨.polynomial 54, [8, 23, 44, 53, 1, 52, 32], ⟨36, true, (140287/1000000)⟩⟩, ⟨.polynomial 64, [0, 24, 41], ⟨13, true, (359391/1000000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (359391/1000000)⟩, ⟨36, true, (140287/1000000)⟩, ⟨259, true, (325951/1000000)⟩, ⟨123, true, (349817/1000000)⟩, ⟨569, true, (139951/1000000)⟩, ⟨236, true, (163817/1000000)⟩, ⟨146, true, (156943/1000000)⟩, ⟨259, true, (325949/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-359391/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-68697/200000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-70043/100000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-325951/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-15763/125000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-73397/500000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-8779/62500),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-340203/1000000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-127719/1000000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (359391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((359391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (68697/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((68697/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (70043/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((70043/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (325951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((325951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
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
  · have he := hb (⟨16, true, (15763/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((15763/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (73397/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((73397/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (8779/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((8779/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (340203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((340203/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (127719/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((127719/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(220939/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((545223/1000000),(220/251)), ((43301/200000),(116487/250000)), ((152221/500000),(110777/200000)), ((622671/1000000),(220/251)), ((31403/125000),(161721/250000)), ((808671/1000000),1), ((31/251),(455909/1000000)), ((31/251),(34409/62500)), ((705371/1000000),1)]

def box0 : Box := [((31/251),(233231/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((266769/500000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((808671/1000000),1), ((31/251),(455909/1000000)), ((31/251),(34409/62500)), ((705371/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(233231/500000)⟩, ⟨0,5,true,(266769/500000)⟩, ⟨1,11,false,(53301/100000)⟩, ⟨2,10,true,(149879/200000)⟩, ⟨2,11,false,(455909/1000000)⟩, ⟨3,12,false,(34409/62500)⟩, ⟨4,10,true,(808671/1000000)⟩, ⟨5,13,true,(705371/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(233231/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((266769/500000),(220/251)), ((167471/1000000),(503721/1000000)), ((142263/500000),(602919/1000000)), ((240417/500000),(220/251)), ((31403/125000),(161721/250000)), ((808671/1000000),1), ((31/251),(455909/1000000)), ((31/251),(34409/62500)), ((705371/1000000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(167471/1000000)⟩, ⟨7,7,false,(602919/1000000)⟩, ⟨8,7,true,(270299/1000000)⟩, ⟨9,9,true,(93271/500000)⟩, ⟨10,8,true,(451803/1000000)⟩, ⟨11,9,true,(31403/125000)⟩, ⟨12,7,true,(142263/500000)⟩, ⟨13,8,true,(240417/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨14,6,true,(43301/200000)⟩, ⟨15,8,true,(622671/1000000)⟩, ⟨7,6,false,(60733/125000)⟩, ⟨7,7,false,(110777/200000)⟩, ⟨12,0,false,(220939/500000)⟩, ⟨12,7,true,(152221/500000)⟩, ⟨7,5,true,(545223/1000000)⟩, ⟨7,6,false,(116487/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  exact coordinate_bounds p hbox hs hstate48


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-13558709325319/125500000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-274147907/3150050000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-51204626539/1000000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((52459033/1575025000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-100609147481/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-263402459847/5020000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-27783914411/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-63723/1000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-548411297267/50200000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((63563/784375))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-159137195793/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨159, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (_hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_,List.forall_mem_nil _⟩
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(220939/500000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((545223/1000000),(220/251)), ((43301/200000),(116487/250000)), ((152221/500000),(110777/200000)), ((622671/1000000),(220/251)), ((31403/125000),(161721/250000)), ((808671/1000000),1), ((31/251),(455909/1000000)), ((31/251),(34409/62500)), ((715409/1000000),1)]

def cutGroup0 : List Cut := [⟨0,13,true,(715409/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact coordinate_bounds p hbox hs hb


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmpmp
