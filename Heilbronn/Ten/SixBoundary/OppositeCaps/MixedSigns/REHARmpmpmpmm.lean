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

/-! The scalar contradiction of the HA/RE route Rmpmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpmm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (1,7,8) false, Bracket.fact (7,9,2) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb21 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (1,7,8) false) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (49064331/125500000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (0,3,7) true (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1778931/3137500))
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,7,8⟩
def clause : Clause := [[(-1,[35, 378]), (1,[37, 358]), (-1,[38, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 2 4 5 7 8
def clause : Clause := [[(-1,[457, 28]), (-1,[578, 24]), (-1,[478, 25]), (1,[458, 27])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 4 5 7 8
def clause : Clause := [[(-1,[457, 38]), (-1,[578, 34]), (-1,[478, 35]), (1,[458, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 5 7 8
def clause : Clause := [[(-1,[457, 389]), (-1,[578, 349]), (-1,[478, 359]), (1,[458, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(1,[357, 148]), (-1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 5 8 2 3 4 7
def clause : Clause := [[(-1,[234, 578]), (-1,[347, 258]), (-1,[247, 358]), (1,[237, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 8 3 4 6 7
def clause : Clause := [[(-1,[346, 578]), (-1,[467, 358]), (1,[367, 458]), (-1,[347, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(-1,[34, 578]), (1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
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
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,2,7,8,9⟩
def clause : Clause := [[(1,[237, 389]), (-1,[238, 379]), (-1,[239, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(-1,[135, 378]), (-1,[357, 138]), (1,[358, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(1,[357, 48]), (-1,[578, 34]), (-1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (-1,[235, 46]), (1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 7 8 2 3 4 5
def clause : Clause := [[(-1,[234, 578]), (1,[345, 278]), (-1,[245, 378]), (-1,[235, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (0,6,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(1,[245, 68]), (-1,[458, 26]), (-1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 4 5 7 8 9
def clause : Clause := [[(-1,[578, 349]), (1,[789, 345]), (-1,[589, 347]), (-1,[579, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(1,[345, 678]), (-1,[456, 378]), (-1,[356, 478]), (-1,[346, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 53, 40], ⟨237, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [68, 62, 67, 63, 17], ⟨36, true, (122101/1000000)⟩⟩, ⟨.polynomial 2, [68, 35, 66, 38, 19], ⟨358, true, (102133/1000000)⟩⟩, ⟨.polynomial 3, [59, 42, 58, 45, 14], ⟨138, true, (2279/20000)⟩⟩, ⟨.polynomial 4, [47, 39, 45, 41, 7], ⟨356, true, (49551/250000)⟩⟩, ⟨.polynomial 5, [59, 45, 58, 47, 16], ⟨147, true, (149273/1000000)⟩⟩, ⟨.polynomial 6, [60, 35, 58, 37, 6], ⟨245, true, (242017/1000000)⟩⟩, ⟨.polynomial 7, [50, 29, 44, 35, 9], ⟨359, true, (159901/1000000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (159901/1000000)⟩, ⟨245, true, (242017/1000000)⟩, ⟨147, true, (149273/1000000)⟩, ⟨356, true, (49551/250000)⟩, ⟨138, true, (2279/20000)⟩, ⟨358, true, (102133/1000000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨237, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [73, 30, 67, 45, 21], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 9, [63, 44, 56, 51, 18], ⟨146, true, (149273/1000000)⟩⟩, ⟨.polynomial 10, [40, 78, 31, 82, 34, 81, 11], ⟨27, true, (32451/250000)⟩⟩, ⟨.polynomial 11, [41, 75, 32, 78, 35, 77, 12], ⟨37, true, (114339/500000)⟩⟩, ⟨.polynomial 12, [49, 56, 47, 60, 7, 57, 20], ⟨156, true, (124357/1000000)⟩⟩, ⟨.polynomial 13, [85, 48, 75, 69, 82, 55, 31], ⟨246, true, (69211/500000)⟩⟩, ⟨.polynomial 14, [77, 49, 75, 56, 76, 51, 32], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 15, [8, 11, 44, 71, 67, 52, 18], ⟨258, true, (144437/500000)⟩⟩]
def state1 : List Endpoint := [⟨258, true, (144437/500000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨246, true, (69211/500000)⟩, ⟨156, true, (124357/1000000)⟩, ⟨37, true, (114339/500000)⟩, ⟨27, true, (32451/250000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨139, true, (2279/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 7, 60, 58, 67, 51, 25], ⟨469, true, (2757/20000)⟩⟩, ⟨.polynomial 17, [66, 8, 61, 54, 65, 52, 26], ⟨569, true, (130007/1000000)⟩⟩, ⟨.polynomial 18, [3, 14, 43, 55, 47, 53, 21], ⟨568, true, (111361/500000)⟩⟩, ⟨.polynomial 19, [49, 51, 40, 57, 43, 11, 20], ⟨379, true, (126529/1000000)⟩⟩, ⟨.polynomial 20, [41, 62, 53, 51, 17, 14, 20], ⟨357, true, (100919/1000000)⟩⟩, ⟨.polynomial 21, [92, 46, 5, 83, 89, 6, 33], ⟨246, true, (13947/100000)⟩⟩, ⟨.polynomial 22, [95, 52, 88, 75, 93, 62, 32], ⟨47, true, (111363/1000000)⟩⟩, ⟨.polynomial 23, [80, 44, 63, 7, 76, 20, 24], ⟨237, true, (79691/500000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (79691/500000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨246, true, (13947/100000)⟩, ⟨357, true, (100919/1000000)⟩, ⟨379, true, (126529/1000000)⟩, ⟨568, true, (111361/500000)⟩, ⟨569, true, (130007/1000000)⟩, ⟨469, true, (2757/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [65, 45, 50, 21, 64, 5, 25], ⟨367, true, (28729/200000)⟩⟩, ⟨.polynomial 25, [92, 46, 88, 58, 91, 49, 29], ⟨78, true, (113431/500000)⟩⟩, ⟨.polynomial 26, [57, 59, 63, 50, 68, 47, 30], ⟨178, true, (233889/1000000)⟩⟩, ⟨.polynomial 27, [15, 4, 67], ⟨34, true, (433041/1000000)⟩⟩, ⟨.polynomial 28, [26, 88, 63], ⟨13, true, (308101/1000000)⟩⟩, ⟨.polynomial 29, [91, 90, 14], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 30, [6, 83, 70], ⟨234, true, (172691/500000)⟩⟩, ⟨.polynomial 31, [9, 75, 14], ⟨249, true, (4629/12500)⟩⟩]
def state3 : List Endpoint := [⟨249, true, (4629/12500)⟩, ⟨234, true, (172691/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨13, true, (308101/1000000)⟩, ⟨34, true, (433041/1000000)⟩, ⟨178, true, (233889/1000000)⟩, ⟨78, true, (113431/500000)⟩, ⟨367, true, (28729/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [81, 76, 14], ⟨259, true, (316007/1000000)⟩⟩, ⟨.polynomial 33, [73, 12, 63], ⟨345, true, (286919/1000000)⟩⟩, ⟨.polynomial 34, [74, 9, 60], ⟨346, true, (65929/200000)⟩⟩, ⟨.polynomial 35, [75, 15, 58], ⟨349, true, (312529/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨123, true, (172691/500000)⟩⟩, ⟨.polynomial 37, [3], ⟨135, false, (713081/1000000)⟩⟩, ⟨.polynomial 38, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 39, [], ⟨19, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (713081/1000000)⟩, ⟨123, true, (172691/500000)⟩, ⟨349, true, (312529/1000000)⟩, ⟨346, true, (65929/200000)⟩, ⟨345, true, (286919/1000000)⟩, ⟨259, true, (316007/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 35, 101, 38, 99, 31, 62], ⟨169, true, (47611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [59, 76, 101, 39, 15, 74, 14], ⟨678, true, (137927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [58, 27, 103, 104, 14, 108], ⟨36, true, (1083/8000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [58, 33, 103, 105, 116, 12, 6], ⟨236, true, (77671/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [59, 34, 104, 106, 33, 97, 90], ⟨267, true, (30817/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [59, 69, 19, 22, 118, 14, 100], ⟨237, true, (84519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 2,1, false⟩, [57, 86, 99, 0, 55, 52], ⟨127, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [58, 87, 100, 1, 10, 50], ⟨137, false, (58081/100000)⟩⟩]
def state5 : List Endpoint := [⟨137, false, (58081/100000)⟩, ⟨127, false, (722479/1000000)⟩, ⟨237, true, (84519/500000)⟩, ⟨267, true, (30817/250000)⟩, ⟨236, true, (77671/500000)⟩, ⟨36, true, (1083/8000)⟩, ⟨678, true, (137927/1000000)⟩, ⟨169, true, (47611/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨137, false, (58081/100000)⟩, ⟨127, false, (722479/1000000)⟩, ⟨237, true, (84519/500000)⟩, ⟨267, true, (30817/250000)⟩, ⟨236, true, (77671/500000)⟩, ⟨36, true, (1083/8000)⟩, ⟨678, true, (137927/1000000)⟩, ⟨169, true, (47611/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (713081/1000000)⟩, ⟨123, true, (172691/500000)⟩, ⟨349, true, (312529/1000000)⟩, ⟨346, true, (65929/200000)⟩, ⟨345, true, (286919/1000000)⟩, ⟨259, true, (316007/1000000)⟩, ⟨249, true, (4629/12500)⟩, ⟨234, true, (172691/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨13, true, (308101/1000000)⟩, ⟨34, true, (433041/1000000)⟩, ⟨178, true, (233889/1000000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨246, true, (13947/100000)⟩, ⟨357, true, (100919/1000000)⟩, ⟨156, true, (124357/1000000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨147, true, (149273/1000000)⟩, ⟨356, true, (49551/250000)⟩, ⟨138, true, (2279/20000)⟩, ⟨237, false, (47399/100000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 35, 40, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88, 90, 92, 93, 95, 97, 98, 101, 102, 103, 106, 107, 109, 110, 112, 114, 116, 117, 118, 119, 121] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [41, 63, 70, 2, 16, 12], ⟨479, true, (96221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [40, 61, 68, 5, 17, 13, 53], ⟨469, true, (163011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [41, 62, 69, 6, 17, 28, 52], ⟨569, true, (133851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 62, 68, 7, 84, 22, 77], ⟨16, true, (59783/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [39, 29, 71, 72, 74, 59, 31], ⟨467, true, (99333/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [6, 53, 8, 72, 77, 34, 63], ⟨368, true, (48287/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [38, 55, 57, 61, 26, 84, 83], ⟨37, true, (55553/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [39, 56, 58, 62, 71, 68, 36], ⟨137, true, (155867/500000)⟩⟩]
def state6 : List Endpoint := [⟨137, true, (155867/500000)⟩, ⟨37, true, (55553/200000)⟩, ⟨368, true, (48287/500000)⟩, ⟨467, true, (99333/1000000)⟩, ⟨16, true, (59783/500000)⟩, ⟨569, true, (133851/1000000)⟩, ⟨469, true, (163011/1000000)⟩, ⟨479, true, (96221/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [40, 57, 59, 63, 21, 36, 2], ⟨367, true, (176193/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [41, 58, 60, 64, 21, 35, 66], ⟨379, true, (10071/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [41, 31, 61, 37, 27, 21, 82], ⟨237, true, (50641/250000)⟩⟩, ⟨.polynomial 40, [4, 33, 74], ⟨34, true, (30133/62500)⟩⟩, ⟨.polynomial 41, [17, 8, 72], ⟨13, true, (347941/1000000)⟩⟩, ⟨.polynomial 42, [89, 86, 11], ⟨49, true, (349011/1000000)⟩⟩, ⟨.polynomial 0, [3, 84, 77], ⟨234, true, (97141/250000)⟩⟩, ⟨.polynomial 43, [19, 80, 74], ⟨239, true, (170671/500000)⟩⟩]
def state7 : List Endpoint := [⟨239, true, (170671/500000)⟩, ⟨234, true, (97141/250000)⟩, ⟨49, true, (349011/1000000)⟩, ⟨13, true, (347941/1000000)⟩, ⟨34, true, (30133/62500)⟩, ⟨237, true, (50641/250000)⟩, ⟨379, true, (10071/62500)⟩, ⟨367, true, (176193/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [39, 81, 14], ⟨249, true, (395481/1000000)⟩⟩, ⟨.polynomial 45, [85, 82, 14], ⟨259, true, (319851/1000000)⟩⟩, ⟨.polynomial 46, [81, 10, 45], ⟨134, true, (554007/1000000)⟩⟩, ⟨.polynomial 47, [82, 10, 14], ⟨346, true, (184263/500000)⟩⟩, ⟨.polynomial 48, [83, 10, 19], ⟨349, true, (350357/1000000)⟩⟩, ⟨.polynomial 49, [16, 72, 27], ⟨468, true, (16513/50000)⟩⟩, ⟨.polynomial 50, [7, 83, 33, 36, 55], ⟨235, true, (10871/31250)⟩⟩, ⟨.polynomial 51, [34, 81, 95, 15, 53], ⟨138, true, (12893/100000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (12893/100000)⟩, ⟨235, true, (10871/31250)⟩, ⟨468, true, (16513/50000)⟩, ⟨349, true, (350357/1000000)⟩, ⟨346, true, (184263/500000)⟩, ⟨134, true, (554007/1000000)⟩, ⟨259, true, (319851/1000000)⟩, ⟨249, true, (395481/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 52, [96, 14, 8, 82, 54], ⟨389, true, (98589/1000000)⟩⟩, ⟨.polynomial 4, [39, 85, 5, 86, 58], ⟨356, true, (126573/500000)⟩⟩, ⟨.polynomial 53, [87, 84, 50, 2, 26], ⟨358, true, (107213/1000000)⟩⟩, ⟨.polynomial 5, [98, 90, 97, 8, 68], ⟨147, true, (76351/500000)⟩⟩, ⟨.polynomial 54, [98, 7, 11, 91, 69], ⟨479, true, (105097/1000000)⟩⟩, ⟨.polynomial 55, [6, 82, 11, 43, 66], ⟨359, true, (187679/1000000)⟩⟩, ⟨.polynomial 8, [17, 80, 104, 91, 72], ⟨139, true, (24733/200000)⟩⟩, ⟨.polynomial 56, [12, 81, 0, 87, 41], ⟨149, true, (11709/125000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (11709/125000)⟩, ⟨139, true, (24733/200000)⟩, ⟨359, true, (187679/1000000)⟩, ⟨479, true, (105097/1000000)⟩, ⟨147, true, (76351/500000)⟩, ⟨358, true, (107213/1000000)⟩, ⟨356, true, (126573/500000)⟩, ⟨389, true, (98589/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨149, true, (11709/125000)⟩, ⟨139, true, (24733/200000)⟩, ⟨359, true, (187679/1000000)⟩, ⟨479, true, (105097/1000000)⟩, ⟨147, true, (76351/500000)⟩, ⟨358, true, (107213/1000000)⟩, ⟨356, true, (126573/500000)⟩, ⟨389, true, (98589/1000000)⟩, ⟨138, true, (12893/100000)⟩, ⟨235, true, (10871/31250)⟩, ⟨468, true, (16513/50000)⟩, ⟨346, true, (184263/500000)⟩, ⟨134, true, (554007/1000000)⟩, ⟨259, true, (319851/1000000)⟩, ⟨249, true, (395481/1000000)⟩, ⟨234, true, (97141/250000)⟩, ⟨49, true, (349011/1000000)⟩, ⟨34, true, (30133/62500)⟩, ⟨237, true, (50641/250000)⟩, ⟨379, true, (10071/62500)⟩, ⟨137, true, (155867/500000)⟩, ⟨467, true, (99333/1000000)⟩, ⟨16, true, (59783/500000)⟩, ⟨169, true, (47611/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (713081/1000000)⟩, ⟨123, true, (172691/500000)⟩, ⟨345, true, (286919/1000000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨178, true, (233889/1000000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 27, 28, 39, 40, 41, 42, 43, 46, 50, 53, 54, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 57, [49, 17, 56, 29, 5, 31, 44], ⟨357, true, (121667/1000000)⟩⟩, ⟨.polynomial 58, [58, 17, 24, 18, 2, 73, 46], ⟨369, true, (29837/250000)⟩⟩, ⟨.polynomial 59, [17, 24, 14, 78, 29, 74, 39], ⟨36, true, (74217/500000)⟩⟩, ⟨.polynomial 60, [15, 64, 60, 17, 14, 65, 42], ⟨146, true, (32557/200000)⟩⟩, ⟨.polynomial 12, [62, 65, 61, 17, 10, 66, 43], ⟨156, true, (34047/250000)⟩⟩, ⟨.polynomial 14, [34, 62, 76, 17, 77, 63, 52], ⟨456, true, (102743/500000)⟩⟩, ⟨.polynomial 17, [70, 7, 67, 64, 19, 63, 46], ⟨569, true, (137133/1000000)⟩⟩, ⟨.polynomial 18, [1, 15, 17, 65, 60, 64, 41], ⟨568, true, (259407/1000000)⟩⟩]
def state10 : List Endpoint := [⟨568, true, (259407/1000000)⟩, ⟨569, true, (137133/1000000)⟩, ⟨456, true, (102743/500000)⟩, ⟨156, true, (34047/250000)⟩, ⟨146, true, (32557/200000)⟩, ⟨36, true, (74217/500000)⟩, ⟨369, true, (29837/250000)⟩, ⟨357, true, (121667/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [87, 2, 17, 80, 86, 19, 56], ⟨246, true, (8801/50000)⟩⟩, ⟨.polynomial 24, [20, 58, 30, 14, 69, 1, 42], ⟨367, true, (88307/500000)⟩⟩, ⟨.polynomial 62, [38, 33, 65, 8, 22, 3, 36], ⟨469, true, (82763/500000)⟩⟩, ⟨.polynomial 63, [26, 41, 78, 67, 38, 62, 45], ⟨278, true, (196533/1000000)⟩⟩, ⟨.polynomial 28, [9, 34, 69], ⟨13, true, (361/1000)⟩⟩, ⟨.polynomial 29, [85, 84, 7], ⟨45, true, (195743/500000)⟩⟩, ⟨.polynomial 31, [5, 75, 3], ⟨249, true, (217273/500000)⟩⟩, ⟨.polynomial 64, [81, 3, 66], ⟨248, true, (382533/1000000)⟩⟩]
def state11 : List Endpoint := [⟨248, true, (382533/1000000)⟩, ⟨249, true, (217273/500000)⟩, ⟨45, true, (195743/500000)⟩, ⟨13, true, (361/1000)⟩, ⟨278, true, (196533/1000000)⟩, ⟨469, true, (82763/500000)⟩, ⟨367, true, (88307/500000)⟩, ⟨246, true, (8801/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [80, 77, 9], ⟨259, true, (323133/1000000)⟩⟩, ⟨.polynomial 33, [77, 16, 71], ⟨345, true, (307667/1000000)⟩⟩, ⟨.polynomial 65, [78, 38, 22], ⟨134, true, (139359/250000)⟩⟩, ⟨.polynomial 34, [79, 9, 40], ⟨346, true, (368947/1000000)⟩⟩, ⟨.polynomial 35, [80, 39, 23], ⟨349, true, (359233/1000000)⟩⟩, ⟨.polynomial 36, [36], ⟨123, true, (97141/250000)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (692333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 29, 94, 20, 93, 24, 73], ⟨169, true, (96253/1000000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (96253/1000000)⟩, ⟨135, false, (692333/1000000)⟩, ⟨123, true, (97141/250000)⟩, ⟨349, true, (359233/1000000)⟩, ⟨346, true, (368947/1000000)⟩, ⟨134, true, (139359/250000)⟩, ⟨345, true, (307667/1000000)⟩, ⟨259, true, (323133/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [69, 20, 46, 96, 103, 39, 2], ⟨236, true, (44109/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [67, 85, 91, 43, 3, 59], ⟨137, false, (287363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [68, 86, 92, 44, 93, 7], ⟨147, true, (30637/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [69, 87, 93, 45, 12, 6], ⟨479, true, (27963/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [68, 85, 91, 3, 13, 7, 28], ⟨469, true, (1433/8000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [69, 86, 92, 4, 12, 31, 79], ⟨569, true, (138769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [69, 28, 91, 5, 107, 17, 100], ⟨16, true, (1261/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 27, 94, 22, 99, 90, 39], ⟨368, true, (20043/200000)⟩⟩]
def state13 : List Endpoint := [⟨368, true, (20043/200000)⟩, ⟨16, true, (1261/10000)⟩, ⟨569, true, (138769/1000000)⟩, ⟨469, true, (1433/8000)⟩, ⟨479, true, (27963/250000)⟩, ⟨147, true, (30637/200000)⟩, ⟨137, false, (287363/500000)⟩, ⟨236, true, (44109/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨368, true, (20043/200000)⟩, ⟨16, true, (1261/10000)⟩, ⟨569, true, (138769/1000000)⟩, ⟨469, true, (1433/8000)⟩, ⟨479, true, (27963/250000)⟩, ⟨147, true, (30637/200000)⟩, ⟨137, false, (287363/500000)⟩, ⟨236, true, (44109/250000)⟩, ⟨169, true, (96253/1000000)⟩, ⟨135, false, (692333/1000000)⟩, ⟨123, true, (97141/250000)⟩, ⟨349, true, (359233/1000000)⟩, ⟨346, true, (368947/1000000)⟩, ⟨134, true, (139359/250000)⟩, ⟨345, true, (307667/1000000)⟩, ⟨248, true, (382533/1000000)⟩, ⟨45, true, (195743/500000)⟩, ⟨246, true, (8801/50000)⟩, ⟨156, true, (34047/250000)⟩, ⟨36, true, (74217/500000)⟩, ⟨369, true, (29837/250000)⟩, ⟨357, true, (121667/1000000)⟩, ⟨359, true, (187679/1000000)⟩, ⟨356, true, (126573/500000)⟩, ⟨389, true, (98589/1000000)⟩, ⟨138, true, (12893/100000)⟩, ⟨235, true, (10871/31250)⟩, ⟨234, true, (97141/250000)⟩, ⟨34, true, (30133/62500)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 23, 27, 29, 30, 31, 34, 38, 39, 40, 41, 47, 49, 56, 57, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [36, 18, 63, 64, 66, 54, 5], ⟨467, true, (99773/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [34, 50, 52, 55, 29, 75, 74], ⟨37, true, (144721/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [35, 51, 53, 56, 29, 28, 70], ⟨237, true, (111969/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [36, 52, 54, 57, 16, 61, 28], ⟨137, true, (20387/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [37, 53, 55, 58, 16, 27, 4], ⟨367, true, (5013/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [38, 54, 56, 59, 16, 27, 29], ⟨379, true, (22723/125000)⟩⟩, ⟨.polynomial 40, [4, 37, 66], ⟨34, true, (98761/200000)⟩⟩, ⟨.polynomial 41, [26, 8, 64], ⟨13, true, (183767/500000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (183767/500000)⟩, ⟨34, true, (98761/200000)⟩, ⟨379, true, (22723/125000)⟩, ⟨367, true, (5013/25000)⟩, ⟨137, true, (20387/62500)⟩, ⟨237, true, (111969/500000)⟩, ⟨37, true, (144721/500000)⟩, ⟨467, true, (99773/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [80, 77, 11], ⟨49, true, (2921/8000)⟩⟩, ⟨.polynomial 0, [6, 75, 69], ⟨234, true, (204969/500000)⟩⟩, ⟨.polynomial 43, [17, 71, 30], ⟨239, true, (24299/62500)⟩⟩, ⟨.polynomial 44, [28, 72, 14], ⟨249, true, (89629/200000)⟩⟩, ⟨.polynomial 45, [76, 73, 14], ⟨259, true, (324769/1000000)⟩⟩, ⟨.polynomial 46, [73, 9, 18], ⟨134, true, (572377/1000000)⟩⟩, ⟨.polynomial 47, [74, 9, 13], ⟨346, true, (393293/1000000)⟩⟩, ⟨.polynomial 48, [75, 9, 19], ⟨349, true, (96659/250000)⟩⟩]
def state15 : List Endpoint := [⟨349, true, (96659/250000)⟩, ⟨346, true, (393293/1000000)⟩, ⟨134, true, (572377/1000000)⟩, ⟨259, true, (324769/1000000)⟩, ⟨249, true, (89629/200000)⟩, ⟨239, true, (24299/62500)⟩, ⟨234, true, (204969/500000)⟩, ⟨49, true, (2921/8000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 66, [95, 32, 94, 9, 64], ⟨24, true, (198723/1000000)⟩⟩, ⟨.polynomial 50, [7, 75, 27, 31, 51], ⟨235, true, (384121/1000000)⟩⟩, ⟨.polynomial 51, [28, 74, 86, 14, 50], ⟨138, true, (140239/1000000)⟩⟩, ⟨.polynomial 52, [87, 13, 8, 75, 51], ⟨389, true, (111949/1000000)⟩⟩, ⟨.polynomial 4, [34, 77, 5, 78, 54], ⟨356, true, (135157/500000)⟩⟩, ⟨.polynomial 53, [79, 77, 42, 2, 27], ⟨358, true, (115397/1000000)⟩⟩, ⟨.polynomial 67, [5, 75, 38, 37, 66], ⟨245, true, (136257/500000)⟩⟩, ⟨.polynomial 5, [90, 83, 89, 9, 65], ⟨147, true, (155291/1000000)⟩⟩]
def state16 : List Endpoint := [⟨147, true, (155291/1000000)⟩, ⟨245, true, (136257/500000)⟩, ⟨358, true, (115397/1000000)⟩, ⟨356, true, (135157/500000)⟩, ⟨389, true, (111949/1000000)⟩, ⟨138, true, (140239/1000000)⟩, ⟨235, true, (384121/1000000)⟩, ⟨24, true, (198723/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [90, 8, 12, 84, 66], ⟨479, true, (11763/100000)⟩⟩, ⟨.polynomial 55, [7, 77, 12, 39, 63], ⟨359, true, (102549/500000)⟩⟩, ⟨.polynomial 8, [18, 76, 96, 84, 69], ⟨139, true, (63213/500000)⟩⟩, ⟨.polynomial 56, [13, 77, 0, 82, 36], ⟨149, true, (99439/1000000)⟩⟩, ⟨.polynomial 57, [77, 21, 84, 44, 6, 59, 72], ⟨357, true, (126407/1000000)⟩⟩, ⟨.polynomial 58, [86, 20, 37, 22, 2, 101, 74], ⟨369, true, (15479/125000)⟩⟩, ⟨.polynomial 59, [20, 31, 16, 106, 40, 102, 67], ⟨36, true, (160937/1000000)⟩⟩, ⟨.polynomial 60, [17, 92, 88, 19, 16, 93, 70], ⟨146, true, (174617/1000000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (174617/1000000)⟩, ⟨36, true, (160937/1000000)⟩, ⟨369, true, (15479/125000)⟩, ⟨357, true, (126407/1000000)⟩, ⟨149, true, (99439/1000000)⟩, ⟨139, true, (63213/500000)⟩, ⟨359, true, (102549/500000)⟩, ⟨479, true, (11763/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨146, true, (174617/1000000)⟩, ⟨36, true, (160937/1000000)⟩, ⟨369, true, (15479/125000)⟩, ⟨357, true, (126407/1000000)⟩, ⟨149, true, (99439/1000000)⟩, ⟨139, true, (63213/500000)⟩, ⟨359, true, (102549/500000)⟩, ⟨479, true, (11763/100000)⟩, ⟨147, true, (155291/1000000)⟩, ⟨245, true, (136257/500000)⟩, ⟨356, true, (135157/500000)⟩, ⟨389, true, (111949/1000000)⟩, ⟨138, true, (140239/1000000)⟩, ⟨235, true, (384121/1000000)⟩, ⟨346, true, (393293/1000000)⟩, ⟨134, true, (572377/1000000)⟩, ⟨259, true, (324769/1000000)⟩, ⟨234, true, (204969/500000)⟩, ⟨34, true, (98761/200000)⟩, ⟨379, true, (22723/125000)⟩, ⟨137, true, (20387/62500)⟩, ⟨237, true, (111969/500000)⟩, ⟨16, true, (1261/10000)⟩, ⟨569, true, (138769/1000000)⟩, ⟨169, true, (96253/1000000)⟩, ⟨135, false, (692333/1000000)⟩, ⟨345, true, (307667/1000000)⟩, ⟨45, true, (195743/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 22, 25, 26, 28, 29, 33, 34, 40, 41, 46, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 12, [57, 60, 56, 16, 10, 61, 38], ⟨156, true, (34729/250000)⟩⟩, ⟨.polynomial 14, [28, 57, 71, 16, 72, 58, 47], ⟨456, true, (42091/200000)⟩⟩, ⟨.polynomial 61, [80, 0, 15, 73, 79, 16, 49], ⟨246, true, (188277/1000000)⟩⟩, ⟨.polynomial 62, [29, 27, 57, 5, 18, 26, 28], ⟨469, true, (179589/1000000)⟩⟩, ⟨.polynomial 68, [21, 52, 13, 59, 17, 54, 38], ⟨278, true, (210897/1000000)⟩⟩, ⟨.polynomial 28, [6, 27, 61], ⟨13, true, (380037/1000000)⟩⟩, ⟨.polynomial 29, [77, 76, 4], ⟨45, true, (79291/200000)⟩⟩, ⟨.polynomial 69, [78, 75, 3], ⟨49, true, (365589/1000000)⟩⟩]
def state18 : List Endpoint := [⟨49, true, (365589/1000000)⟩, ⟨45, true, (79291/200000)⟩, ⟨13, true, (380037/1000000)⟩, ⟨278, true, (210897/1000000)⟩, ⟨469, true, (179589/1000000)⟩, ⟨246, true, (188277/1000000)⟩, ⟨456, true, (42091/200000)⟩, ⟨156, true, (34729/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 31, [5, 68, 4], ⟨249, true, (230433/500000)⟩⟩, ⟨.polynomial 64, [74, 4, 59], ⟨248, true, (396897/1000000)⟩⟩, ⟨.polynomial 33, [69, 13, 63], ⟨345, true, (312407/1000000)⟩⟩, ⟨.polynomial 65, [70, 31, 19], ⟨134, true, (574483/1000000)⟩⟩, ⟨.polynomial 35, [71, 31, 19], ⟨349, true, (196207/500000)⟩⟩, ⟨.polynomial 70, [35, 41], ⟨69, true, (95407/1000000)⟩⟩, ⟨.polynomial 36, [31], ⟨123, true, (204969/500000)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (687593/1000000)⟩⟩]
def state19 : List Endpoint := [⟨135, false, (687593/1000000)⟩, ⟨123, true, (204969/500000)⟩, ⟨69, true, (95407/1000000)⟩, ⟨349, true, (196207/500000)⟩, ⟨134, true, (574483/1000000)⟩, ⟨345, true, (312407/1000000)⟩, ⟨248, true, (396897/1000000)⟩, ⟨249, true, (230433/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 26, 86, 17, 85, 21, 65], ⟨169, true, (48273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [63, 73, 39, 18, 9, 4, 21], ⟨469, true, (192919/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [62, 18, 40, 89, 96, 35, 3], ⟨236, true, (9261/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [60, 78, 84, 40, 4, 52], ⟨137, false, (285857/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [61, 79, 85, 41, 86, 8], ⟨147, true, (155587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [62, 80, 86, 42, 12, 8], ⟨479, true, (30059/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 78, 84, 3, 38, 28, 71], ⟨569, true, (70727/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 25, 83, 4, 99, 17, 92], ⟨16, true, (128451/1000000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (128451/1000000)⟩, ⟨569, true, (70727/500000)⟩, ⟨479, true, (30059/250000)⟩, ⟨147, true, (155587/1000000)⟩, ⟨137, false, (285857/500000)⟩, ⟨236, true, (9261/50000)⟩, ⟨469, true, (192919/1000000)⟩, ⟨169, true, (48273/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 24, 86, 21, 91, 82, 36], ⟨368, true, (103147/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [60, 24, 87, 88, 90, 78, 4], ⟨467, true, (100043/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [58, 74, 76, 79, 44, 99, 98], ⟨37, true, (14611/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [59, 75, 77, 80, 44, 40, 94], ⟨237, true, (118823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [60, 76, 78, 81, 16, 85, 40], ⟨137, true, (21011/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [61, 77, 79, 82, 43, 39, 4], ⟨367, true, (211933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [62, 78, 80, 83, 17, 36, 41], ⟨379, true, (25103/125000)⟩⟩, ⟨.polynomial 40, [4, 61, 90], ⟨34, true, (496583/1000000)⟩⟩]
def state21 : List Endpoint := [⟨34, true, (496583/1000000)⟩, ⟨379, true, (25103/125000)⟩, ⟨367, true, (211933/1000000)⟩, ⟨137, true, (21011/62500)⟩, ⟨237, true, (118823/500000)⟩, ⟨37, true, (14611/50000)⟩, ⟨467, true, (100043/1000000)⟩, ⟨368, true, (103147/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨34, true, (496583/1000000)⟩, ⟨379, true, (25103/125000)⟩, ⟨367, true, (211933/1000000)⟩, ⟨137, true, (21011/62500)⟩, ⟨237, true, (118823/500000)⟩, ⟨467, true, (100043/1000000)⟩, ⟨16, true, (128451/1000000)⟩, ⟨569, true, (70727/500000)⟩, ⟨479, true, (30059/250000)⟩, ⟨147, true, (155587/1000000)⟩, ⟨137, false, (285857/500000)⟩, ⟨236, true, (9261/50000)⟩, ⟨469, true, (192919/1000000)⟩, ⟨169, true, (48273/500000)⟩, ⟨135, false, (687593/1000000)⟩, ⟨123, true, (204969/500000)⟩, ⟨69, true, (95407/1000000)⟩, ⟨345, true, (312407/1000000)⟩, ⟨248, true, (396897/1000000)⟩, ⟨45, true, (79291/200000)⟩, ⟨246, true, (188277/1000000)⟩, ⟨36, true, (160937/1000000)⟩, ⟨369, true, (15479/125000)⟩, ⟨357, true, (126407/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 29, 33, 34, 35, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104, 106, 107, 108, 109, 110] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [21, 6, 52], ⟨13, true, (95597/250000)⟩⟩, ⟨.polynomial 42, [66, 17, 13], ⟨49, true, (190663/500000)⟩⟩, ⟨.polynomial 0, [6, 63, 57], ⟨234, true, (211823/500000)⟩⟩, ⟨.polynomial 43, [14, 59, 25], ⟨239, true, (100513/250000)⟩⟩, ⟨.polynomial 44, [24, 60, 16], ⟨249, true, (118549/250000)⟩⟩, ⟨.polynomial 45, [64, 61, 12], ⟨259, true, (163727/500000)⟩⟩, ⟨.polynomial 46, [61, 9, 15], ⟨134, true, (584763/1000000)⟩⟩, ⟨.polynomial 47, [62, 9, 12], ⟨346, true, (25311/62500)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (25311/62500)⟩, ⟨134, true, (584763/1000000)⟩, ⟨259, true, (163727/500000)⟩, ⟨249, true, (118549/250000)⟩, ⟨239, true, (100513/250000)⟩, ⟨234, true, (211823/500000)⟩, ⟨49, true, (190663/500000)⟩, ⟨13, true, (95597/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 48, [63, 9, 16], ⟨349, true, (20703/50000)⟩⟩, ⟨.polynomial 66, [80, 28, 79, 9, 52], ⟨24, true, (100067/500000)⟩⟩, ⟨.polynomial 50, [7, 63, 25, 27, 39], ⟨235, true, (3217/8000)⟩⟩, ⟨.polynomial 51, [26, 62, 73, 14, 38], ⟨138, true, (18299/125000)⟩⟩, ⟨.polynomial 52, [74, 13, 8, 63, 39], ⟨389, true, (7393/62500)⟩⟩, ⟨.polynomial 4, [30, 65, 5, 66, 42], ⟨356, true, (277877/1000000)⟩⟩, ⟨.polynomial 53, [67, 65, 37, 2, 24], ⟨358, true, (1852/15625)⟩⟩, ⟨.polynomial 67, [5, 63, 34, 33, 54], ⟨245, true, (70781/250000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (70781/250000)⟩, ⟨358, true, (1852/15625)⟩, ⟨356, true, (277877/1000000)⟩, ⟨389, true, (7393/62500)⟩, ⟨138, true, (18299/125000)⟩, ⟨235, true, (3217/8000)⟩, ⟨24, true, (100067/500000)⟩, ⟨349, true, (20703/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 54, [77, 7, 11, 71, 53], ⟨479, true, (25033/200000)⟩⟩, ⟨.polynomial 55, [6, 64, 11, 34, 50], ⟨359, true, (105613/500000)⟩⟩, ⟨.polynomial 8, [17, 63, 81, 71, 56], ⟨139, true, (128519/1000000)⟩⟩, ⟨.polynomial 56, [12, 64, 0, 69, 33], ⟨149, true, (3193/31250)⟩⟩, ⟨.polynomial 57, [64, 20, 71, 39, 5, 46, 59], ⟨357, true, (63913/500000)⟩⟩, ⟨.polynomial 58, [73, 19, 34, 21, 2, 86, 61], ⟨369, true, (1583/12500)⟩⟩, ⟨.polynomial 59, [19, 28, 15, 90, 37, 87, 54], ⟨36, true, (41907/250000)⟩⟩, ⟨.polynomial 60, [16, 79, 75, 18, 15, 80, 57], ⟨146, true, (180807/1000000)⟩⟩]
def state24 : List Endpoint := [⟨146, true, (180807/1000000)⟩, ⟨36, true, (41907/250000)⟩, ⟨369, true, (1583/12500)⟩, ⟨357, true, (63913/500000)⟩, ⟨149, true, (3193/31250)⟩, ⟨139, true, (128519/1000000)⟩, ⟨359, true, (105613/500000)⟩, ⟨479, true, (25033/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [77, 80, 76, 18, 10, 81, 58], ⟨156, true, (140181/1000000)⟩⟩, ⟨.polynomial 14, [44, 77, 89, 18, 90, 78, 67], ⟨456, true, (212901/1000000)⟩⟩, ⟨.polynomial 61, [97, 0, 15, 91, 96, 18, 69], ⟨246, true, (97083/500000)⟩⟩, ⟨.polynomial 71, [80, 88, 87, 82, 42, 76, 63], ⟨147, true, (157873/1000000)⟩⟩, ⟨.polynomial 68, [25, 72, 12, 79, 17, 74, 58], ⟨278, true, (109633/500000)⟩⟩, ⟨.polynomial 72, [6, 93, 15], ⟨35, true, (107701/200000)⟩⟩, ⟨.polynomial 28, [7, 36, 82], ⟨13, true, (389079/1000000)⟩⟩, ⟨.polynomial 29, [96, 95, 5], ⟨45, true, (398901/1000000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (398901/1000000)⟩, ⟨13, true, (389079/1000000)⟩, ⟨35, true, (107701/200000)⟩, ⟨278, true, (109633/500000)⟩, ⟨147, true, (157873/1000000)⟩, ⟨246, true, (97083/500000)⟩, ⟨456, true, (212901/1000000)⟩, ⟨156, true, (140181/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [5, 88, 44], ⟨249, true, (96017/200000)⟩⟩, ⟨.polynomial 64, [94, 4, 79], ⟨248, true, (202633/500000)⟩⟩, ⟨.polynomial 33, [89, 13, 83], ⟨345, true, (156913/500000)⟩⟩, ⟨.polynomial 65, [90, 38, 7], ⟨134, true, (587049/1000000)⟩⟩, ⟨.polynomial 35, [91, 37, 19], ⟨349, true, (418989/1000000)⟩⟩, ⟨.polynomial 70, [43, 61], ⟨69, true, (19437/200000)⟩⟩, ⟨.polynomial 36, [35], ⟨123, true, (211823/500000)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (343087/500000)⟩⟩]
def state26 : List Endpoint := [⟨135, false, (343087/500000)⟩, ⟨123, true, (211823/500000)⟩, ⟨69, true, (19437/200000)⟩, ⟨349, true, (418989/1000000)⟩, ⟨134, true, (587049/1000000)⟩, ⟨345, true, (156913/500000)⟩, ⟨248, true, (202633/500000)⟩, ⟨249, true, (96017/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨135, false, (343087/500000)⟩, ⟨123, true, (211823/500000)⟩, ⟨69, true, (19437/200000)⟩, ⟨349, true, (418989/1000000)⟩, ⟨134, true, (587049/1000000)⟩, ⟨345, true, (156913/500000)⟩, ⟨248, true, (202633/500000)⟩, ⟨249, true, (96017/200000)⟩, ⟨45, true, (398901/1000000)⟩, ⟨13, true, (389079/1000000)⟩, ⟨35, true, (107701/200000)⟩, ⟨147, true, (157873/1000000)⟩, ⟨246, true, (97083/500000)⟩, ⟨156, true, (140181/1000000)⟩, ⟨146, true, (180807/1000000)⟩, ⟨36, true, (41907/250000)⟩, ⟨369, true, (1583/12500)⟩, ⟨357, true, (63913/500000)⟩, ⟨149, true, (3193/31250)⟩, ⟨139, true, (128519/1000000)⟩, ⟨359, true, (105613/500000)⟩, ⟨356, true, (277877/1000000)⟩, ⟨389, true, (7393/62500)⟩, ⟨138, true, (18299/125000)⟩, ⟨235, true, (3217/8000)⟩, ⟨346, true, (25311/62500)⟩, ⟨259, true, (163727/500000)⟩, ⟨234, true, (211823/500000)⟩, ⟨49, true, (190663/500000)⟩, ⟨34, true, (496583/1000000)⟩, ⟨237, true, (118823/500000)⟩, ⟨16, true, (128451/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 32, 34, 37, 38, 40, 44, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 21, 72, 15, 71, 19, 53], ⟨169, true, (1512/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [51, 61, 32, 16, 29, 4, 19], ⟨469, true, (203171/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [50, 16, 33, 75, 81, 29, 3], ⟨236, true, (190241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [48, 66, 72, 33, 4, 40], ⟨137, false, (284891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [49, 67, 73, 34, 11, 7], ⟨479, true, (126689/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [48, 65, 71, 2, 31, 25, 58], ⟨569, true, (17837/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [48, 22, 70, 3, 83, 15, 77], ⟨16, true, (4049/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 21, 73, 19, 77, 69, 30], ⟨368, true, (104827/1000000)⟩⟩]
def state27 : List Endpoint := [⟨368, true, (104827/1000000)⟩, ⟨16, true, (4049/31250)⟩, ⟨569, true, (17837/125000)⟩, ⟨479, true, (126689/1000000)⟩, ⟨137, false, (284891/500000)⟩, ⟨236, true, (190241/1000000)⟩, ⟨469, true, (203171/1000000)⟩, ⟨169, true, (1512/15625)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [47, 21, 74, 75, 77, 65, 19], ⟨467, true, (100301/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [45, 61, 63, 66, 38, 19, 83], ⟨37, true, (147491/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [46, 62, 64, 67, 37, 34, 80], ⟨237, true, (245189/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [47, 63, 65, 68, 15, 72, 34], ⟨137, true, (342391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [48, 64, 66, 69, 37, 33, 4], ⟨367, true, (13587/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [49, 65, 67, 70, 16, 33, 35], ⟨379, true, (211927/1000000)⟩⟩, ⟨.polynomial 40, [4, 48, 77], ⟨34, true, (99869/200000)⟩⟩, ⟨.polynomial 41, [30, 8, 75], ⟨13, true, (97549/250000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (97549/250000)⟩, ⟨34, true, (99869/200000)⟩, ⟨379, true, (211927/1000000)⟩, ⟨367, true, (13587/62500)⟩, ⟨137, true, (342391/1000000)⟩, ⟨237, true, (245189/1000000)⟩, ⟨37, true, (147491/500000)⟩, ⟨467, true, (100301/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [89, 18, 14], ⟨49, true, (98339/250000)⟩⟩, ⟨.polynomial 0, [6, 86, 80], ⟨234, true, (431189/1000000)⟩⟩, ⟨.polynomial 43, [15, 82, 34], ⟨239, true, (409881/1000000)⟩⟩, ⟨.polynomial 44, [31, 83, 17], ⟨249, true, (490337/1000000)⟩⟩, ⟨.polynomial 45, [87, 84, 14], ⟨259, true, (41087/125000)⟩⟩, ⟨.polynomial 46, [84, 9, 32], ⟨134, true, (37079/62500)⟩⟩, ⟨.polynomial 47, [85, 9, 13], ⟨346, true, (410693/1000000)⟩⟩, ⟨.polynomial 48, [86, 9, 18], ⟨349, true, (6744/15625)⟩⟩]
def state29 : List Endpoint := [⟨349, true, (6744/15625)⟩, ⟨346, true, (410693/1000000)⟩, ⟨134, true, (37079/62500)⟩, ⟨259, true, (41087/125000)⟩, ⟨249, true, (490337/1000000)⟩, ⟨239, true, (409881/1000000)⟩, ⟨234, true, (431189/1000000)⟩, ⟨49, true, (98339/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 66, [103, 32, 102, 9, 75], ⟨24, true, (201273/1000000)⟩⟩, ⟨.polynomial 50, [7, 86, 26, 30, 62], ⟨235, true, (82451/200000)⟩⟩, ⟨.polynomial 51, [27, 85, 96, 14, 61], ⟨138, true, (150301/1000000)⟩⟩, ⟨.polynomial 52, [97, 13, 8, 86, 62], ⟨389, true, (61001/500000)⟩⟩, ⟨.polynomial 4, [33, 88, 5, 89, 65], ⟨356, true, (140741/500000)⟩⟩, ⟨.polynomial 53, [90, 88, 46, 2, 25], ⟨358, true, (120171/1000000)⟩⟩, ⟨.polynomial 67, [5, 86, 38, 36, 77], ⟨245, true, (289269/1000000)⟩⟩, ⟨.polynomial 54, [100, 7, 11, 94, 76], ⟨479, true, (129913/1000000)⟩⟩]
def state30 : List Endpoint := [⟨479, true, (129913/1000000)⟩, ⟨245, true, (289269/1000000)⟩, ⟨358, true, (120171/1000000)⟩, ⟨356, true, (140741/500000)⟩, ⟨389, true, (61001/500000)⟩, ⟨138, true, (150301/1000000)⟩, ⟨235, true, (82451/200000)⟩, ⟨24, true, (201273/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨479, true, (129913/1000000)⟩, ⟨245, true, (289269/1000000)⟩, ⟨358, true, (120171/1000000)⟩, ⟨356, true, (140741/500000)⟩, ⟨389, true, (61001/500000)⟩, ⟨138, true, (150301/1000000)⟩, ⟨235, true, (82451/200000)⟩, ⟨346, true, (410693/1000000)⟩, ⟨134, true, (37079/62500)⟩, ⟨259, true, (41087/125000)⟩, ⟨249, true, (490337/1000000)⟩, ⟨234, true, (431189/1000000)⟩, ⟨49, true, (98339/250000)⟩, ⟨13, true, (97549/250000)⟩, ⟨34, true, (99869/200000)⟩, ⟨379, true, (211927/1000000)⟩, ⟨137, true, (342391/1000000)⟩, ⟨237, true, (245189/1000000)⟩, ⟨37, true, (147491/500000)⟩, ⟨16, true, (4049/31250)⟩, ⟨469, true, (203171/1000000)⟩, ⟨169, true, (1512/15625)⟩, ⟨135, false, (343087/500000)⟩, ⟨123, true, (211823/500000)⟩, ⟨345, true, (156913/500000)⟩, ⟨45, true, (398901/1000000)⟩, ⟨35, true, (107701/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 25, 30, 31, 32, 33, 37, 40, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [6, 50, 9, 24, 36], ⟨359, true, (106971/500000)⟩⟩, ⟨.polynomial 8, [14, 49, 67, 57, 42], ⟨139, true, (129619/1000000)⟩⟩, ⟨.polynomial 56, [10, 50, 0, 55, 24], ⟨149, true, (103737/1000000)⟩⟩, ⟨.polynomial 57, [50, 17, 57, 28, 5, 32, 45], ⟨357, true, (128713/1000000)⟩⟩, ⟨.polynomial 58, [59, 16, 25, 18, 2, 72, 47], ⟨369, true, (128763/1000000)⟩⟩, ⟨.polynomial 59, [16, 24, 13, 76, 28, 73, 40], ⟨36, true, (171639/1000000)⟩⟩, ⟨.polynomial 60, [14, 65, 61, 16, 13, 66, 43], ⟨146, true, (184557/1000000)⟩⟩, ⟨.polynomial 12, [63, 66, 62, 16, 10, 67, 44], ⟨156, true, (7039/50000)⟩⟩]
def state31 : List Endpoint := [⟨156, true, (7039/50000)⟩, ⟨146, true, (184557/1000000)⟩, ⟨36, true, (171639/1000000)⟩, ⟨369, true, (128763/1000000)⟩, ⟨357, true, (128713/1000000)⟩, ⟨149, true, (103737/1000000)⟩, ⟨139, true, (129619/1000000)⟩, ⟨359, true, (106971/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 14, [33, 63, 75, 16, 76, 64, 53], ⟨456, true, (214443/1000000)⟩⟩, ⟨.polynomial 61, [83, 0, 15, 77, 82, 16, 55], ⟨246, true, (24653/125000)⟩⟩, ⟨.polynomial 22, [84, 62, 36, 74, 83, 68, 49], ⟨47, true, (56227/500000)⟩⟩, ⟨.polynomial 71, [67, 75, 74, 69, 34, 63, 50], ⟨147, true, (79783/500000)⟩⟩, ⟨.polynomial 68, [23, 59, 13, 66, 18, 61, 45], ⟨278, true, (8959/40000)⟩⟩, ⟨.polynomial 27, [31, 2, 71], ⟨34, true, (125109/250000)⟩⟩, ⟨.polynomial 72, [8, 81, 17], ⟨35, true, (546121/1000000)⟩⟩, ⟨.polynomial 28, [9, 34, 70], ⟨13, true, (394207/1000000)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (394207/1000000)⟩, ⟨35, true, (546121/1000000)⟩, ⟨34, true, (125109/250000)⟩, ⟨278, true, (8959/40000)⟩, ⟨147, true, (79783/500000)⟩, ⟨47, true, (56227/500000)⟩, ⟨246, true, (24653/125000)⟩, ⟨456, true, (214443/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 29, [84, 83, 7], ⟨45, true, (400443/1000000)⟩⟩, ⟨.polynomial 31, [7, 76, 37], ⟨249, true, (98679/200000)⟩⟩, ⟨.polynomial 64, [82, 5, 67], ⟨248, true, (16399/40000)⟩⟩, ⟨.polynomial 33, [77, 15, 71], ⟨345, true, (314713/1000000)⟩⟩, ⟨.polynomial 65, [78, 36, 8], ⟨134, true, (594957/1000000)⟩⟩, ⟨.polynomial 35, [79, 36, 21], ⟨349, true, (10871/25000)⟩⟩, ⟨.polynomial 70, [41, 49], ⟨69, true, (9803/100000)⟩⟩, ⟨.polynomial 36, [34], ⟨123, true, (431189/1000000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (431189/1000000)⟩, ⟨69, true, (9803/100000)⟩, ⟨349, true, (10871/25000)⟩, ⟨134, true, (594957/1000000)⟩, ⟨345, true, (314713/1000000)⟩, ⟨248, true, (16399/40000)⟩, ⟨249, true, (98679/200000)⟩, ⟨45, true, (400443/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [4], ⟨135, false, (685287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 28, 92, 19, 91, 23, 73], ⟨169, true, (19377/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [71, 81, 45, 20, 38, 4, 23], ⟨469, true, (209549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [70, 20, 46, 95, 101, 38, 3], ⟨236, true, (192961/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [68, 86, 92, 45, 4, 60], ⟨137, false, (568719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [69, 87, 93, 46, 11, 7], ⟨479, true, (65399/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [68, 85, 91, 2, 39, 29, 78], ⟨569, true, (71627/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [68, 26, 90, 3, 103, 15, 97], ⟨16, true, (130201/1000000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (130201/1000000)⟩, ⟨569, true, (71627/500000)⟩, ⟨479, true, (65399/500000)⟩, ⟨137, false, (568719/1000000)⟩, ⟨236, true, (192961/1000000)⟩, ⟨469, true, (209549/1000000)⟩, ⟨169, true, (19377/200000)⟩, ⟨135, false, (685287/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 25, 93, 22, 97, 89, 37], ⟨368, true, (105893/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [67, 25, 94, 95, 97, 85, 21], ⟨467, true, (100491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [65, 81, 83, 86, 20, 19, 103], ⟨37, true, (29771/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [66, 82, 84, 87, 46, 41, 100], ⟨237, true, (249393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [67, 83, 85, 88, 15, 92, 41], ⟨137, true, (346321/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [68, 84, 86, 89, 44, 40, 4], ⟨367, true, (27521/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [69, 85, 87, 90, 16, 37, 42], ⟨379, true, (218291/1000000)⟩⟩, ⟨.polynomial 40, [4, 28, 97], ⟨34, true, (125791/250000)⟩⟩]
def state35 : List Endpoint := [⟨34, true, (125791/250000)⟩, ⟨379, true, (218291/1000000)⟩, ⟨367, true, (27521/125000)⟩, ⟨137, true, (346321/1000000)⟩, ⟨237, true, (249393/1000000)⟩, ⟨37, true, (29771/100000)⟩, ⟨467, true, (100491/1000000)⟩, ⟨368, true, (105893/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨34, true, (125791/250000)⟩, ⟨379, true, (218291/1000000)⟩, ⟨367, true, (27521/125000)⟩, ⟨137, true, (346321/1000000)⟩, ⟨237, true, (249393/1000000)⟩, ⟨37, true, (29771/100000)⟩, ⟨467, true, (100491/1000000)⟩, ⟨16, true, (130201/1000000)⟩, ⟨569, true, (71627/500000)⟩, ⟨479, true, (65399/500000)⟩, ⟨137, false, (568719/1000000)⟩, ⟨236, true, (192961/1000000)⟩, ⟨469, true, (209549/1000000)⟩, ⟨169, true, (19377/200000)⟩, ⟨135, false, (685287/1000000)⟩, ⟨123, true, (431189/1000000)⟩, ⟨69, true, (9803/100000)⟩, ⟨345, true, (314713/1000000)⟩, ⟨248, true, (16399/40000)⟩, ⟨45, true, (400443/1000000)⟩, ⟨35, true, (546121/1000000)⟩, ⟨147, true, (79783/500000)⟩, ⟨47, true, (56227/500000)⟩, ⟨246, true, (24653/125000)⟩, ⟨36, true, (171639/1000000)⟩, ⟨369, true, (128763/1000000)⟩, ⟨357, true, (128713/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 25, 28, 29, 30, 34, 35, 36, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [24, 7, 54], ⟨13, true, (9871/25000)⟩⟩, ⟨.polynomial 42, [68, 17, 13], ⟨49, true, (400579/1000000)⟩⟩, ⟨.polynomial 0, [6, 65, 59], ⟨234, true, (435393/1000000)⟩⟩, ⟨.polynomial 43, [14, 61, 28], ⟨239, true, (103681/250000)⟩⟩, ⟨.polynomial 44, [27, 62, 16], ⟨249, true, (499773/1000000)⟩⟩, ⟨.polynomial 45, [66, 63, 13], ⟨259, true, (164627/500000)⟩⟩, ⟨.polynomial 46, [63, 9, 27], ⟨134, true, (598887/1000000)⟩⟩, ⟨.polynomial 47, [64, 9, 13], ⟨346, true, (413659/1000000)⟩⟩]
def state36 : List Endpoint := [⟨346, true, (413659/1000000)⟩, ⟨134, true, (598887/1000000)⟩, ⟨259, true, (164627/500000)⟩, ⟨249, true, (499773/1000000)⟩, ⟨239, true, (103681/250000)⟩, ⟨234, true, (435393/1000000)⟩, ⟨49, true, (400579/1000000)⟩, ⟨13, true, (9871/25000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 48, [65, 9, 17], ⟨349, true, (442089/1000000)⟩⟩, ⟨.polynomial 66, [82, 28, 81, 9, 54], ⟨24, true, (50663/250000)⟩⟩, ⟨.polynomial 50, [7, 65, 25, 27, 41], ⟨235, true, (417933/1000000)⟩⟩, ⟨.polynomial 51, [26, 64, 75, 14, 40], ⟨138, true, (19069/125000)⟩⟩, ⟨.polynomial 52, [76, 13, 8, 65, 41], ⟨389, true, (124201/1000000)⟩⟩, ⟨.polynomial 4, [30, 67, 5, 68, 44], ⟨356, true, (283369/1000000)⟩⟩, ⟨.polynomial 53, [69, 67, 40, 2, 24], ⟨358, true, (6057/50000)⟩⟩, ⟨.polynomial 67, [5, 65, 34, 33, 56], ⟨245, true, (146557/500000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (146557/500000)⟩, ⟨358, true, (6057/50000)⟩, ⟨356, true, (283369/1000000)⟩, ⟨389, true, (124201/1000000)⟩, ⟨138, true, (19069/125000)⟩, ⟨235, true, (417933/1000000)⟩, ⟨24, true, (50663/250000)⟩, ⟨349, true, (442089/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 54, [79, 7, 11, 73, 55], ⟨479, true, (132719/1000000)⟩⟩, ⟨.polynomial 55, [6, 66, 11, 34, 52], ⟨359, true, (215447/1000000)⟩⟩, ⟨.polynomial 8, [17, 65, 83, 73, 58], ⟨139, true, (65137/500000)⟩⟩, ⟨.polynomial 56, [12, 66, 0, 71, 33], ⟨149, true, (104753/1000000)⟩⟩, ⟨.polynomial 57, [66, 20, 73, 39, 5, 42, 61], ⟨357, true, (64847/500000)⟩⟩, ⟨.polynomial 59, [18, 28, 14, 91, 36, 88, 55], ⟨36, true, (43493/250000)⟩⟩, ⟨.polynomial 73, [76, 17, 35, 19, 3, 45, 56], ⟨369, true, (32617/250000)⟩⟩, ⟨.polynomial 60, [16, 81, 77, 18, 15, 82, 59], ⟨146, true, (186783/1000000)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (186783/1000000)⟩, ⟨369, true, (32617/250000)⟩, ⟨36, true, (43493/250000)⟩, ⟨357, true, (64847/500000)⟩, ⟨149, true, (104753/1000000)⟩, ⟨139, true, (65137/500000)⟩, ⟨359, true, (215447/1000000)⟩, ⟨479, true, (132719/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 12, [79, 82, 78, 18, 10, 83, 60], ⟨156, true, (70541/500000)⟩⟩, ⟨.polynomial 14, [44, 79, 91, 18, 92, 80, 69], ⟨456, true, (215453/1000000)⟩⟩, ⟨.polynomial 61, [99, 0, 15, 93, 98, 18, 71], ⟨246, true, (99439/500000)⟩⟩, ⟨.polynomial 22, [100, 78, 47, 90, 99, 84, 65], ⟨47, true, (22679/200000)⟩⟩, ⟨.polynomial 71, [83, 91, 90, 85, 43, 79, 66], ⟨147, true, (80249/500000)⟩⟩, ⟨.polynomial 68, [26, 75, 13, 82, 18, 77, 61], ⟨278, true, (22669/100000)⟩⟩, ⟨.polynomial 27, [35, 2, 87], ⟨34, true, (100821/200000)⟩⟩, ⟨.polynomial 72, [9, 97, 17], ⟨35, true, (550341/1000000)⟩⟩]
def state39 : List Endpoint := [⟨35, true, (550341/1000000)⟩, ⟨34, true, (100821/200000)⟩, ⟨278, true, (22669/100000)⟩, ⟨147, true, (80249/500000)⟩, ⟨47, true, (22679/200000)⟩, ⟨246, true, (99439/500000)⟩, ⟨456, true, (215453/1000000)⟩, ⟨156, true, (70541/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 28, [10, 39, 86], ⟨13, true, (397173/1000000)⟩⟩, ⟨.polynomial 29, [100, 99, 7], ⟨45, true, (401453/1000000)⟩⟩, ⟨.polynomial 31, [7, 92, 46], ⟨249, true, (501427/1000000)⟩⟩, ⟨.polynomial 64, [98, 5, 83], ⟨248, true, (41269/100000)⟩⟩, ⟨.polynomial 33, [93, 15, 87], ⟨345, true, (157847/500000)⟩⟩, ⟨.polynomial 65, [94, 40, 8], ⟨134, true, (599819/1000000)⟩⟩, ⟨.polynomial 35, [95, 39, 21], ⟨349, true, (44401/100000)⟩⟩, ⟨.polynomial 70, [46, 66], ⟨69, true, (98509/1000000)⟩⟩]
def state40 : List Endpoint := [⟨69, true, (98509/1000000)⟩, ⟨349, true, (44401/100000)⟩, ⟨134, true, (599819/1000000)⟩, ⟨345, true, (157847/500000)⟩, ⟨248, true, (41269/100000)⟩, ⟨249, true, (501427/1000000)⟩, ⟨45, true, (401453/1000000)⟩, ⟨13, true, (397173/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨69, true, (98509/1000000)⟩, ⟨349, true, (44401/100000)⟩, ⟨134, true, (599819/1000000)⟩, ⟨345, true, (157847/500000)⟩, ⟨248, true, (41269/100000)⟩, ⟨249, true, (501427/1000000)⟩, ⟨45, true, (401453/1000000)⟩, ⟨13, true, (397173/1000000)⟩, ⟨35, true, (550341/1000000)⟩, ⟨34, true, (100821/200000)⟩, ⟨147, true, (80249/500000)⟩, ⟨47, true, (22679/200000)⟩, ⟨246, true, (99439/500000)⟩, ⟨156, true, (70541/500000)⟩, ⟨146, true, (186783/1000000)⟩, ⟨369, true, (32617/250000)⟩, ⟨36, true, (43493/250000)⟩, ⟨357, true, (64847/500000)⟩, ⟨149, true, (104753/1000000)⟩, ⟨139, true, (65137/500000)⟩, ⟨359, true, (215447/1000000)⟩, ⟨356, true, (283369/1000000)⟩, ⟨389, true, (124201/1000000)⟩, ⟨138, true, (19069/125000)⟩, ⟨235, true, (417933/1000000)⟩, ⟨346, true, (413659/1000000)⟩, ⟨259, true, (164627/500000)⟩, ⟨234, true, (435393/1000000)⟩, ⟨49, true, (400579/1000000)⟩, ⟨237, true, (249393/1000000)⟩, ⟨16, true, (130201/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 32, 34, 37, 38, 44, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 36, [27], ⟨123, true, (435393/1000000)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (342153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 23, 72, 18, 71, 21, 53], ⟨169, true, (48477/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [51, 61, 33, 19, 31, 4, 21], ⟨469, true, (42673/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [50, 18, 34, 75, 81, 31, 3], ⟨236, true, (48623/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [48, 66, 72, 34, 4, 40], ⟨137, false, (568127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [49, 67, 73, 35, 11, 7], ⟨479, true, (66611/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [48, 65, 71, 2, 33, 27, 58], ⟨569, true, (28709/200000)⟩⟩]
def state41 : List Endpoint := [⟨569, true, (28709/200000)⟩, ⟨479, true, (66611/500000)⟩, ⟨137, false, (568127/1000000)⟩, ⟨236, true, (48623/250000)⟩, ⟨469, true, (42673/200000)⟩, ⟨169, true, (48477/500000)⟩, ⟨135, false, (342153/500000)⟩, ⟨123, true, (435393/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [48, 23, 70, 3, 83, 15, 77], ⟨16, true, (130567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 23, 73, 21, 77, 69, 32], ⟨368, true, (6657/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [47, 23, 74, 75, 77, 65, 20], ⟨467, true, (25149/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [45, 61, 63, 66, 20, 19, 83], ⟨37, true, (299587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [46, 62, 64, 67, 39, 36, 80], ⟨237, true, (7867/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [47, 63, 65, 68, 15, 72, 36], ⟨137, true, (174329/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [48, 64, 66, 69, 39, 35, 4], ⟨367, true, (221647/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [49, 65, 67, 70, 16, 35, 37], ⟨379, true, (221983/1000000)⟩⟩]
def state42 : List Endpoint := [⟨379, true, (221983/1000000)⟩, ⟨367, true, (221647/1000000)⟩, ⟨137, true, (174329/500000)⟩, ⟨237, true, (7867/31250)⟩, ⟨37, true, (299587/1000000)⟩, ⟨467, true, (25149/250000)⟩, ⟨368, true, (6657/62500)⟩, ⟨16, true, (130567/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 40, [4, 27, 77], ⟨34, true, (252991/500000)⟩⟩, ⟨.polynomial 41, [33, 8, 75], ⟨13, true, (397539/1000000)⟩⟩, ⟨.polynomial 42, [89, 18, 14], ⟨49, true, (202437/500000)⟩⟩, ⟨.polynomial 0, [6, 86, 80], ⟨234, true, (27359/62500)⟩⟩, ⟨.polynomial 43, [15, 82, 35], ⟨239, true, (10449/25000)⟩⟩, ⟨.polynomial 44, [33, 83, 17], ⟨249, true, (505243/1000000)⟩⟩, ⟨.polynomial 45, [87, 84, 14], ⟨259, true, (65909/200000)⟩⟩, ⟨.polynomial 46, [84, 9, 33], ⟨134, true, (150539/250000)⟩⟩]
def state43 : List Endpoint := [⟨134, true, (150539/250000)⟩, ⟨259, true, (65909/200000)⟩, ⟨249, true, (505243/1000000)⟩, ⟨239, true, (10449/25000)⟩, ⟨234, true, (27359/62500)⟩, ⟨49, true, (202437/500000)⟩, ⟨13, true, (397539/1000000)⟩, ⟨34, true, (252991/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [85, 9, 13], ⟨346, true, (415243/1000000)⟩⟩, ⟨.polynomial 48, [86, 9, 18], ⟨349, true, (89641/200000)⟩⟩, ⟨.polynomial 66, [103, 32, 102, 9, 75], ⟨24, true, (25457/125000)⟩⟩, ⟨.polynomial 50, [7, 86, 26, 30, 62], ⟨235, true, (8427/20000)⟩⟩, ⟨.polynomial 51, [27, 85, 96, 14, 61], ⟨138, true, (38459/250000)⟩⟩, ⟨.polynomial 52, [97, 13, 8, 86, 62], ⟨389, true, (125561/1000000)⟩⟩, ⟨.polynomial 4, [33, 88, 5, 89, 65], ⟨356, true, (28443/100000)⟩⟩, ⟨.polynomial 53, [90, 88, 48, 2, 25], ⟨358, true, (121823/1000000)⟩⟩]
def state44 : List Endpoint := [⟨358, true, (121823/1000000)⟩, ⟨356, true, (28443/100000)⟩, ⟨389, true, (125561/1000000)⟩, ⟨138, true, (38459/250000)⟩, ⟨235, true, (8427/20000)⟩, ⟨24, true, (25457/125000)⟩, ⟨349, true, (89641/200000)⟩, ⟨346, true, (415243/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨358, true, (121823/1000000)⟩, ⟨356, true, (28443/100000)⟩, ⟨389, true, (125561/1000000)⟩, ⟨138, true, (38459/250000)⟩, ⟨235, true, (8427/20000)⟩, ⟨24, true, (25457/125000)⟩, ⟨349, true, (89641/200000)⟩, ⟨346, true, (415243/1000000)⟩, ⟨134, true, (150539/250000)⟩, ⟨259, true, (65909/200000)⟩, ⟨249, true, (505243/1000000)⟩, ⟨234, true, (27359/62500)⟩, ⟨49, true, (202437/500000)⟩, ⟨13, true, (397539/1000000)⟩, ⟨34, true, (252991/500000)⟩, ⟨379, true, (221983/1000000)⟩, ⟨137, true, (174329/500000)⟩, ⟨237, true, (7867/31250)⟩, ⟨37, true, (299587/1000000)⟩, ⟨16, true, (130567/1000000)⟩, ⟨469, true, (42673/200000)⟩, ⟨169, true, (48477/500000)⟩, ⟨135, false, (342153/500000)⟩, ⟨123, true, (435393/1000000)⟩, ⟨345, true, (157847/500000)⟩, ⟨248, true, (41269/100000)⟩, ⟨45, true, (401453/1000000)⟩, ⟨35, true, (550341/1000000)⟩, ⟨47, true, (22679/200000)⟩, ⟨246, true, (99439/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 23, 28, 29, 30, 31, 35, 36, 38, 40, 43, 44, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 67, [5, 52, 26, 25, 43], ⟨245, true, (295483/1000000)⟩⟩, ⟨.polynomial 54, [66, 7, 11, 60, 42], ⟨479, true, (134351/1000000)⟩⟩, ⟨.polynomial 55, [6, 53, 11, 26, 40], ⟨359, true, (43311/200000)⟩⟩, ⟨.polynomial 8, [16, 52, 70, 60, 45], ⟨139, true, (65327/500000)⟩⟩, ⟨.polynomial 56, [12, 53, 0, 58, 26], ⟨149, true, (13177/125000)⟩⟩, ⟨.polynomial 57, [53, 19, 60, 31, 5, 33, 48], ⟨357, true, (130421/1000000)⟩⟩, ⟨.polynomial 59, [17, 25, 14, 78, 29, 75, 43], ⟨36, true, (175297/1000000)⟩⟩, ⟨.polynomial 73, [63, 17, 28, 18, 3, 36, 44], ⟨369, true, (5267/40000)⟩⟩]
def state45 : List Endpoint := [⟨369, true, (5267/40000)⟩, ⟨36, true, (175297/1000000)⟩, ⟨357, true, (130421/1000000)⟩, ⟨149, true, (13177/125000)⟩, ⟨139, true, (65327/500000)⟩, ⟨359, true, (43311/200000)⟩, ⟨479, true, (134351/1000000)⟩, ⟨245, true, (295483/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [16, 68, 64, 18, 15, 69, 47], ⟨146, true, (94029/500000)⟩⟩, ⟨.polynomial 12, [66, 69, 65, 18, 10, 70, 48], ⟨156, true, (141249/1000000)⟩⟩, ⟨.polynomial 14, [36, 66, 78, 18, 79, 67, 56], ⟨456, true, (27007/125000)⟩⟩, ⟨.polynomial 61, [86, 0, 15, 80, 85, 18, 58], ⟨246, true, (199809/1000000)⟩⟩, ⟨.polynomial 22, [87, 65, 39, 77, 86, 71, 52], ⟨47, true, (28479/250000)⟩⟩, ⟨.polynomial 71, [70, 78, 77, 72, 36, 66, 53], ⟨147, true, (161017/1000000)⟩⟩, ⟨.polynomial 68, [25, 62, 13, 69, 18, 64, 49], ⟨278, true, (228299/1000000)⟩⟩, ⟨.polynomial 27, [33, 2, 74], ⟨34, true, (506503/1000000)⟩⟩]
def state46 : List Endpoint := [⟨34, true, (506503/1000000)⟩, ⟨278, true, (228299/1000000)⟩, ⟨147, true, (161017/1000000)⟩, ⟨47, true, (28479/250000)⟩, ⟨246, true, (199809/1000000)⟩, ⟨456, true, (27007/125000)⟩, ⟨156, true, (141249/1000000)⟩, ⟨146, true, (94029/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 72, [9, 84, 17], ⟨35, true, (552727/1000000)⟩⟩, ⟨.polynomial 28, [10, 36, 73], ⟨13, true, (24929/62500)⟩⟩, ⟨.polynomial 29, [87, 86, 7], ⟨45, true, (50257/125000)⟩⟩, ⟨.polynomial 31, [7, 79, 39], ⟨249, true, (253087/500000)⟩⟩, ⟨.polynomial 64, [85, 5, 70], ⟨248, true, (414299/1000000)⟩⟩, ⟨.polynomial 33, [80, 15, 74], ⟨345, true, (316421/1000000)⟩⟩, ⟨.polynomial 65, [81, 38, 8], ⟨134, true, (24107/40000)⟩⟩, ⟨.polynomial 35, [82, 38, 21], ⟨349, true, (224667/500000)⟩⟩]
def state47 : List Endpoint := [⟨349, true, (224667/500000)⟩, ⟨134, true, (24107/40000)⟩, ⟨345, true, (316421/1000000)⟩, ⟨248, true, (414299/1000000)⟩, ⟨249, true, (253087/500000)⟩, ⟨45, true, (50257/125000)⟩, ⟨13, true, (24929/62500)⟩, ⟨35, true, (552727/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 70, [43, 54], ⟨69, true, (49393/500000)⟩⟩, ⟨.polynomial 36, [36], ⟨123, true, (27359/62500)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (683579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 28, 95, 20, 94, 23, 76], ⟨169, true, (19399/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [74, 84, 47, 21, 40, 4, 23], ⟨469, true, (4313/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [73, 20, 48, 98, 104, 40, 3], ⟨236, true, (48839/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [71, 89, 95, 47, 4, 64], ⟨137, false, (141949/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [72, 90, 96, 48, 11, 7], ⟨479, true, (134641/1000000)⟩⟩]
def state48 : List Endpoint := [⟨479, true, (134641/1000000)⟩, ⟨137, false, (141949/250000)⟩, ⟨236, true, (48839/250000)⟩, ⟨469, true, (4313/20000)⟩, ⟨169, true, (19399/200000)⟩, ⟨135, false, (683579/1000000)⟩, ⟨123, true, (27359/62500)⟩, ⟨69, true, (49393/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [71, 24, 92, 2, 105, 14, 99], ⟨16, true, (16347/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 24, 95, 21, 99, 91, 36], ⟨368, true, (26717/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 25, 96, 22, 43, 85, 83], ⟨569, true, (17969/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [71, 25, 97, 98, 100, 88, 21], ⟨467, true, (20131/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [69, 84, 86, 89, 20, 19, 106], ⟨37, true, (12029/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [70, 85, 87, 90, 48, 41, 103], ⟨237, true, (63279/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [71, 86, 88, 91, 15, 95, 41], ⟨137, true, (35001/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [72, 87, 89, 92, 46, 40, 5], ⟨367, true, (222463/1000000)⟩⟩]
def state49 : List Endpoint := [⟨367, true, (222463/1000000)⟩, ⟨137, true, (35001/100000)⟩, ⟨237, true, (63279/250000)⟩, ⟨37, true, (12029/40000)⟩, ⟨467, true, (20131/200000)⟩, ⟨569, true, (17969/125000)⟩, ⟨368, true, (26717/250000)⟩, ⟨16, true, (16347/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨367, true, (222463/1000000)⟩, ⟨137, true, (35001/100000)⟩, ⟨237, true, (63279/250000)⟩, ⟨37, true, (12029/40000)⟩, ⟨467, true, (20131/200000)⟩, ⟨569, true, (17969/125000)⟩, ⟨16, true, (16347/125000)⟩, ⟨479, true, (134641/1000000)⟩, ⟨137, false, (141949/250000)⟩, ⟨236, true, (48839/250000)⟩, ⟨469, true, (4313/20000)⟩, ⟨169, true, (19399/200000)⟩, ⟨135, false, (683579/1000000)⟩, ⟨123, true, (27359/62500)⟩, ⟨69, true, (49393/500000)⟩, ⟨349, true, (224667/500000)⟩, ⟨345, true, (316421/1000000)⟩, ⟨248, true, (414299/1000000)⟩, ⟨45, true, (50257/125000)⟩, ⟨35, true, (552727/1000000)⟩, ⟨147, true, (161017/1000000)⟩, ⟨47, true, (28479/250000)⟩, ⟨246, true, (199809/1000000)⟩, ⟨369, true, (5267/40000)⟩, ⟨36, true, (175297/1000000)⟩, ⟨357, true, (130421/1000000)⟩, ⟨359, true, (43311/200000)⟩, ⟨389, true, (125561/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 26, 27, 28, 32, 33, 34, 37, 42, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [31, 46, 48, 51, 15, 26, 27], ⟨379, true, (112113/500000)⟩⟩, ⟨.polynomial 40, [4, 22, 58], ⟨34, true, (507641/1000000)⟩⟩, ⟨.polynomial 41, [26, 8, 56], ⟨13, true, (399073/1000000)⟩⟩, ⟨.polynomial 42, [70, 17, 13], ⟨49, true, (101859/250000)⟩⟩, ⟨.polynomial 0, [6, 67, 61], ⟨234, true, (109779/250000)⟩⟩, ⟨.polynomial 43, [14, 63, 28], ⟨239, true, (420031/1000000)⟩⟩, ⟨.polynomial 44, [28, 64, 16], ⟨249, true, (508459/1000000)⟩⟩, ⟨.polynomial 45, [68, 65, 12], ⟨259, true, (41219/125000)⟩⟩]
def state50 : List Endpoint := [⟨259, true, (41219/125000)⟩, ⟨249, true, (508459/1000000)⟩, ⟨239, true, (420031/1000000)⟩, ⟨234, true, (109779/250000)⟩, ⟨49, true, (101859/250000)⟩, ⟨13, true, (399073/1000000)⟩, ⟨34, true, (507641/1000000)⟩, ⟨379, true, (112113/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 46, [65, 9, 28], ⟨134, true, (604027/1000000)⟩⟩, ⟨.polynomial 47, [66, 9, 13], ⟨346, true, (208059/500000)⟩⟩, ⟨.polynomial 48, [67, 9, 17], ⟨349, true, (451867/1000000)⟩⟩, ⟨.polynomial 66, [84, 29, 83, 9, 56], ⟨24, true, (204249/1000000)⟩⟩, ⟨.polynomial 50, [7, 67, 25, 28, 44], ⟨235, true, (423389/1000000)⟩⟩, ⟨.polynomial 51, [26, 66, 77, 14, 43], ⟨138, true, (77281/500000)⟩⟩, ⟨.polynomial 52, [78, 13, 8, 67, 44], ⟨389, true, (126407/1000000)⟩⟩, ⟨.polynomial 4, [31, 69, 5, 70, 47], ⟨356, true, (71259/250000)⟩⟩]
def state51 : List Endpoint := [⟨356, true, (71259/250000)⟩, ⟨389, true, (126407/1000000)⟩, ⟨138, true, (77281/500000)⟩, ⟨235, true, (423389/1000000)⟩, ⟨24, true, (204249/1000000)⟩, ⟨349, true, (451867/1000000)⟩, ⟨346, true, (208059/500000)⟩, ⟨134, true, (604027/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 53, [71, 69, 41, 2, 24], ⟨358, true, (122257/1000000)⟩⟩, ⟨.polynomial 67, [5, 67, 35, 34, 58], ⟨245, true, (74223/250000)⟩⟩, ⟨.polynomial 54, [81, 7, 11, 75, 57], ⟨479, true, (3383/25000)⟩⟩, ⟨.polynomial 55, [6, 68, 11, 35, 55], ⟨359, true, (217303/1000000)⟩⟩, ⟨.polynomial 8, [17, 67, 85, 75, 60], ⟨139, true, (13087/100000)⟩⟩, ⟨.polynomial 56, [12, 68, 0, 73, 33], ⟨149, true, (52911/500000)⟩⟩, ⟨.polynomial 57, [68, 20, 75, 40, 5, 43, 63], ⟨357, true, (2617/20000)⟩⟩, ⟨.polynomial 59, [18, 29, 14, 93, 36, 90, 58], ⟨36, true, (88027/500000)⟩⟩]
def state52 : List Endpoint := [⟨36, true, (88027/500000)⟩, ⟨357, true, (2617/20000)⟩, ⟨149, true, (52911/500000)⟩, ⟨139, true, (13087/100000)⟩, ⟨359, true, (217303/1000000)⟩, ⟨479, true, (3383/25000)⟩, ⟨245, true, (74223/250000)⟩, ⟨358, true, (122257/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 73, [78, 17, 35, 19, 3, 46, 59], ⟨369, true, (132377/1000000)⟩⟩, ⟨.polynomial 60, [16, 83, 79, 18, 15, 84, 62], ⟨146, true, (94397/500000)⟩⟩, ⟨.polynomial 12, [81, 84, 80, 18, 10, 85, 63], ⟨156, true, (141349/1000000)⟩⟩, ⟨.polynomial 14, [45, 81, 93, 18, 94, 82, 71], ⟨456, true, (43281/200000)⟩⟩, ⟨.polynomial 61, [101, 0, 15, 95, 100, 18, 73], ⟨246, true, (200341/1000000)⟩⟩, ⟨.polynomial 22, [102, 80, 48, 92, 101, 86, 67], ⟨47, true, (114211/1000000)⟩⟩, ⟨.polynomial 71, [85, 93, 92, 87, 43, 81, 68], ⟨147, true, (40327/250000)⟩⟩, ⟨.polynomial 68, [26, 77, 13, 84, 18, 79, 64], ⟨278, true, (57313/250000)⟩⟩]
def state53 : List Endpoint := [⟨278, true, (57313/250000)⟩, ⟨147, true, (40327/250000)⟩, ⟨47, true, (114211/1000000)⟩, ⟨246, true, (200341/1000000)⟩, ⟨456, true, (43281/200000)⟩, ⟨156, true, (141349/1000000)⟩, ⟨146, true, (94397/500000)⟩, ⟨369, true, (132377/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨278, true, (57313/250000)⟩, ⟨147, true, (40327/250000)⟩, ⟨47, true, (114211/1000000)⟩, ⟨246, true, (200341/1000000)⟩, ⟨456, true, (43281/200000)⟩, ⟨156, true, (141349/1000000)⟩, ⟨146, true, (94397/500000)⟩, ⟨369, true, (132377/1000000)⟩, ⟨36, true, (88027/500000)⟩, ⟨357, true, (2617/20000)⟩, ⟨149, true, (52911/500000)⟩, ⟨139, true, (13087/100000)⟩, ⟨359, true, (217303/1000000)⟩, ⟨479, true, (3383/25000)⟩, ⟨356, true, (71259/250000)⟩, ⟨389, true, (126407/1000000)⟩, ⟨138, true, (77281/500000)⟩, ⟨235, true, (423389/1000000)⟩, ⟨346, true, (208059/500000)⟩, ⟨259, true, (41219/125000)⟩, ⟨234, true, (109779/250000)⟩, ⟨49, true, (101859/250000)⟩, ⟨379, true, (112113/500000)⟩, ⟨137, true, (35001/100000)⟩, ⟨237, true, (63279/250000)⟩, ⟨37, true, (12029/40000)⟩, ⟨16, true, (16347/125000)⟩, ⟨469, true, (4313/20000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 22, 24, 27, 28, 31, 33, 34, 35, 38, 42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 27, [25, 2, 57], ⟨34, true, (15873/31250)⟩⟩, ⟨.polynomial 72, [9, 67, 15], ⟨35, true, (55409/100000)⟩⟩, ⟨.polynomial 28, [10, 28, 56], ⟨13, true, (39983/100000)⟩⟩, ⟨.polynomial 29, [70, 69, 7], ⟨45, true, (80481/200000)⟩⟩, ⟨.polynomial 31, [7, 62, 31], ⟨249, true, (508991/1000000)⟩⟩, ⟨.polynomial 64, [68, 5, 53], ⟨248, true, (103813/250000)⟩⟩, ⟨.polynomial 33, [63, 15, 57], ⟨345, true, (6337/20000)⟩⟩, ⟨.polynomial 65, [64, 30, 8], ⟨134, true, (302159/500000)⟩⟩]
def state54 : List Endpoint := [⟨134, true, (302159/500000)⟩, ⟨345, true, (6337/20000)⟩, ⟨248, true, (103813/250000)⟩, ⟨249, true, (508991/1000000)⟩, ⟨45, true, (80481/200000)⟩, ⟨13, true, (39983/100000)⟩, ⟨35, true, (55409/100000)⟩, ⟨34, true, (15873/31250)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 35, [65, 30, 21], ⟨349, true, (226273/500000)⟩⟩, ⟨.polynomial 70, [35, 37], ⟨69, true, (1546/15625)⟩⟩, ⟨.polynomial 36, [30], ⟨123, true, (109779/250000)⟩⟩, ⟨.polynomial 37, [4], ⟨135, false, (13663/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 26, 78, 20, 77, 23, 59], ⟨169, true, (48509/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 67, 39, 21, 34, 4, 23], ⟨469, true, (8681/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [56, 20, 40, 81, 87, 34, 3], ⟨236, true, (9793/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [54, 72, 78, 39, 4, 47], ⟨137, false, (283801/500000)⟩⟩]
def state55 : List Endpoint := [⟨137, false, (283801/500000)⟩, ⟨236, true, (9793/50000)⟩, ⟨469, true, (8681/40000)⟩, ⟨169, true, (48509/500000)⟩, ⟨135, false, (13663/20000)⟩, ⟨123, true, (109779/250000)⟩, ⟨69, true, (1546/15625)⟩, ⟨349, true, (226273/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [55, 73, 79, 40, 11, 7], ⟨479, true, (135491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [54, 24, 75, 2, 88, 14, 82], ⟨16, true, (26179/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 24, 78, 21, 82, 74, 34], ⟨368, true, (107071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [54, 25, 79, 22, 38, 68, 66], ⟨569, true, (28799/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [54, 25, 80, 81, 83, 71, 21], ⟨467, true, (100687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [52, 67, 69, 72, 20, 19, 89], ⟨37, true, (30139/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [53, 68, 70, 73, 42, 39, 86], ⟨237, true, (31741/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [54, 69, 71, 74, 15, 78, 39], ⟨137, true, (175391/500000)⟩⟩]
def state56 : List Endpoint := [⟨137, true, (175391/500000)⟩, ⟨237, true, (31741/125000)⟩, ⟨37, true, (30139/100000)⟩, ⟨467, true, (100687/1000000)⟩, ⟨569, true, (28799/200000)⟩, ⟨368, true, (107071/1000000)⟩, ⟨16, true, (26179/200000)⟩, ⟨479, true, (135491/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [55, 70, 72, 75, 42, 38, 5], ⟨367, true, (111461/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [56, 71, 73, 76, 16, 37, 40], ⟨379, true, (225611/1000000)⟩⟩, ⟨.polynomial 40, [4, 28, 83], ⟨34, true, (508601/1000000)⟩⟩, ⟨.polynomial 41, [35, 9, 81], ⟨13, true, (399949/1000000)⟩⟩, ⟨.polynomial 42, [95, 18, 14], ⟨49, true, (408969/1000000)⟩⟩, ⟨.polynomial 0, [6, 92, 86], ⟨234, true, (54991/125000)⟩⟩, ⟨.polynomial 43, [15, 88, 37], ⟨239, true, (421237/1000000)⟩⟩, ⟨.polynomial 44, [34, 89, 17], ⟨249, true, (255183/500000)⟩⟩]
def state57 : List Endpoint := [⟨249, true, (255183/500000)⟩, ⟨239, true, (421237/1000000)⟩, ⟨234, true, (54991/125000)⟩, ⟨49, true, (408969/1000000)⟩, ⟨13, true, (399949/1000000)⟩, ⟨34, true, (508601/1000000)⟩, ⟨379, true, (225611/1000000)⟩, ⟨367, true, (111461/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨249, true, (255183/500000)⟩, ⟨239, true, (421237/1000000)⟩, ⟨234, true, (54991/125000)⟩, ⟨49, true, (408969/1000000)⟩, ⟨13, true, (399949/1000000)⟩, ⟨34, true, (508601/1000000)⟩, ⟨379, true, (225611/1000000)⟩, ⟨367, true, (111461/500000)⟩, ⟨137, true, (175391/500000)⟩, ⟨237, true, (31741/125000)⟩, ⟨37, true, (30139/100000)⟩, ⟨467, true, (100687/1000000)⟩, ⟨569, true, (28799/200000)⟩, ⟨16, true, (26179/200000)⟩, ⟨479, true, (135491/1000000)⟩, ⟨137, false, (283801/500000)⟩, ⟨469, true, (8681/40000)⟩, ⟨169, true, (48509/500000)⟩, ⟨135, false, (13663/20000)⟩, ⟨123, true, (109779/250000)⟩, ⟨345, true, (6337/20000)⟩, ⟨248, true, (103813/250000)⟩, ⟨45, true, (80481/200000)⟩, ⟨35, true, (55409/100000)⟩, ⟨147, true, (40327/250000)⟩, ⟨47, true, (114211/1000000)⟩, ⟨246, true, (200341/1000000)⟩, ⟨357, true, (2617/20000)⟩, ⟨459, false, (249/1000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 25, 26, 28, 30, 33, 34, 35, 41, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 45, [60, 57, 12], ⟨259, true, (65999/200000)⟩⟩, ⟨.polynomial 46, [57, 9, 25], ⟨134, true, (60509/100000)⟩⟩, ⟨.polynomial 47, [58, 9, 13], ⟨346, true, (416609/1000000)⟩⟩, ⟨.polynomial 48, [59, 9, 17], ⟨349, true, (227051/500000)⟩⟩, ⟨.polynomial 66, [76, 26, 75, 9, 48], ⟨24, true, (204591/1000000)⟩⟩, ⟨.polynomial 50, [7, 59, 24, 25, 36], ⟨235, true, (42459/100000)⟩⟩, ⟨.polynomial 51, [25, 58, 69, 14, 35], ⟨138, true, (154983/1000000)⟩⟩, ⟨.polynomial 52, [70, 13, 8, 59, 36], ⟨389, true, (25383/200000)⟩⟩]
def state58 : List Endpoint := [⟨389, true, (25383/200000)⟩, ⟨138, true, (154983/1000000)⟩, ⟨235, true, (42459/100000)⟩, ⟨24, true, (204591/1000000)⟩, ⟨349, true, (227051/500000)⟩, ⟨346, true, (416609/1000000)⟩, ⟨134, true, (60509/100000)⟩, ⟨259, true, (65999/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 4, [28, 61, 5, 62, 39], ⟨356, true, (142689/500000)⟩⟩, ⟨.polynomial 53, [63, 61, 36, 2, 24], ⟨358, true, (122513/1000000)⟩⟩, ⟨.polynomial 67, [5, 59, 32, 31, 50], ⟨245, true, (297721/1000000)⟩⟩, ⟨.polynomial 54, [73, 7, 11, 67, 49], ⟨479, true, (4247/31250)⟩⟩, ⟨.polynomial 55, [6, 60, 11, 32, 47], ⟨359, true, (108901/500000)⟩⟩, ⟨.polynomial 8, [17, 59, 77, 67, 52], ⟨139, true, (130993/1000000)⟩⟩, ⟨.polynomial 56, [12, 60, 0, 65, 32], ⟨149, true, (21211/200000)⟩⟩, ⟨.polynomial 57, [60, 20, 67, 37, 5, 40, 55], ⟨357, true, (65549/500000)⟩⟩]
def state59 : List Endpoint := [⟨357, true, (65549/500000)⟩, ⟨149, true, (21211/200000)⟩, ⟨139, true, (130993/1000000)⟩, ⟨359, true, (108901/500000)⟩, ⟨479, true, (4247/31250)⟩, ⟨245, true, (297721/1000000)⟩, ⟨358, true, (122513/1000000)⟩, ⟨356, true, (142689/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 59, [18, 29, 14, 85, 35, 82, 50], ⟨36, true, (176493/1000000)⟩⟩, ⟨.polynomial 73, [70, 17, 34, 19, 3, 43, 51], ⟨369, true, (33197/250000)⟩⟩, ⟨.polynomial 60, [16, 75, 71, 18, 15, 76, 54], ⟨146, true, (94611/500000)⟩⟩, ⟨.polynomial 12, [73, 76, 72, 18, 10, 77, 55], ⟨156, true, (70711/500000)⟩⟩, ⟨.polynomial 14, [42, 73, 85, 18, 86, 74, 63], ⟨456, true, (54151/250000)⟩⟩, ⟨.polynomial 15, [10, 14, 70, 40, 42, 75, 52], ⟨258, true, (443359/1000000)⟩⟩, ⟨.polynomial 61, [94, 1, 16, 88, 93, 19, 66], ⟨246, true, (40129/200000)⟩⟩, ⟨.polynomial 22, [95, 73, 46, 85, 94, 79, 60], ⟨47, true, (114379/1000000)⟩⟩]
def state60 : List Endpoint := [⟨47, true, (114379/1000000)⟩, ⟨246, true, (40129/200000)⟩, ⟨258, true, (443359/1000000)⟩, ⟨456, true, (54151/250000)⟩, ⟨156, true, (70711/500000)⟩, ⟨146, true, (94611/500000)⟩, ⟨369, true, (33197/250000)⟩, ⟨36, true, (176493/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 71, [78, 86, 85, 80, 43, 74, 61], ⟨147, true, (161477/1000000)⟩⟩, ⟨.polynomial 74, [80, 84, 46, 78, 88, 6, 63], ⟨168, true, (98281/1000000)⟩⟩, ⟨.polynomial 68, [28, 71, 15, 78, 20, 73, 58], ⟨278, true, (114907/500000)⟩⟩, ⟨.polynomial 27, [37, 3, 83], ⟨34, true, (508769/1000000)⟩⟩, ⟨.polynomial 72, [11, 93, 19], ⟨35, true, (554871/1000000)⟩⟩, ⟨.polynomial 28, [12, 42, 82], ⟨13, true, (100097/250000)⟩⟩, ⟨.polynomial 29, [96, 95, 9], ⟨45, true, (100651/250000)⟩⟩, ⟨.polynomial 31, [8, 88, 47], ⟨249, true, (51067/100000)⟩⟩]
def state61 : List Endpoint := [⟨249, true, (51067/100000)⟩, ⟨45, true, (100651/250000)⟩, ⟨13, true, (100097/250000)⟩, ⟨35, true, (554871/1000000)⟩, ⟨34, true, (508769/1000000)⟩, ⟨278, true, (114907/500000)⟩, ⟨168, true, (98281/1000000)⟩, ⟨147, true, (161477/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 64, [94, 5, 79], ⟨248, true, (207907/500000)⟩⟩, ⟨.polynomial 33, [89, 17, 83], ⟨345, true, (158549/500000)⟩⟩, ⟨.polynomial 65, [90, 42, 9], ⟨134, true, (605259/1000000)⟩⟩, ⟨.polynomial 35, [91, 41, 23], ⟨349, true, (90903/200000)⟩⟩, ⟨.polynomial 36, [38], ⟨123, true, (54991/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 28, 102, 20, 101, 23, 83], ⟨169, true, (97031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [81, 91, 51, 21, 41, 2, 23], ⟨469, true, (27231/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [80, 20, 52, 105, 111, 41, 2], ⟨236, true, (49039/250000)⟩⟩]
def state62 : List Endpoint := [⟨236, true, (49039/250000)⟩, ⟨469, true, (27231/125000)⟩, ⟨169, true, (97031/1000000)⟩, ⟨123, true, (54991/125000)⟩, ⟨349, true, (90903/200000)⟩, ⟨134, true, (605259/1000000)⟩, ⟨345, true, (158549/500000)⟩, ⟨248, true, (207907/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨236, true, (49039/250000)⟩, ⟨469, true, (27231/125000)⟩, ⟨169, true, (97031/1000000)⟩, ⟨123, true, (54991/125000)⟩, ⟨349, true, (90903/200000)⟩, ⟨134, true, (605259/1000000)⟩, ⟨345, true, (158549/500000)⟩, ⟨248, true, (207907/500000)⟩, ⟨249, true, (51067/100000)⟩, ⟨45, true, (100651/250000)⟩, ⟨13, true, (100097/250000)⟩, ⟨35, true, (554871/1000000)⟩, ⟨34, true, (508769/1000000)⟩, ⟨168, true, (98281/1000000)⟩, ⟨147, true, (161477/1000000)⟩, ⟨47, true, (114379/1000000)⟩, ⟨246, true, (40129/200000)⟩, ⟨258, true, (443359/1000000)⟩, ⟨156, true, (70711/500000)⟩, ⟨146, true, (94611/500000)⟩, ⟨369, true, (33197/250000)⟩, ⟨36, true, (176493/1000000)⟩, ⟨357, true, (65549/500000)⟩, ⟨149, true, (21211/200000)⟩, ⟨359, true, (108901/500000)⟩, ⟨356, true, (142689/500000)⟩, ⟨389, true, (25383/200000)⟩, ⟨138, true, (154983/1000000)⟩, ⟨235, true, (42459/100000)⟩, ⟨346, true, (416609/1000000)⟩, ⟨259, true, (65999/200000)⟩, ⟨234, true, (54991/125000)⟩, ⟨237, true, (31741/125000)⟩, ⟨459, false, (249/1000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 31, 32, 33, 34, 37, 39, 42, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [43, 59, 64, 32, 71, 21, 68], ⟨67, true, (20953/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [44, 60, 65, 33, 4, 37], ⟨137, false, (8867/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [45, 61, 66, 34, 10, 6], ⟨479, true, (27201/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [46, 62, 67, 35, 33, 27, 55], ⟨579, true, (143981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [45, 24, 64, 4, 76, 14, 70], ⟨16, true, (32741/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [44, 24, 67, 21, 70, 63, 32], ⟨368, true, (107189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 25, 68, 22, 36, 58, 56], ⟨569, true, (144163/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [45, 25, 69, 70, 71, 61, 21], ⟨467, true, (50353/500000)⟩⟩]
def state63 : List Endpoint := [⟨467, true, (50353/500000)⟩, ⟨569, true, (144163/1000000)⟩, ⟨368, true, (107189/1000000)⟩, ⟨16, true, (32741/250000)⟩, ⟨579, true, (143981/1000000)⟩, ⟨479, true, (27201/200000)⟩, ⟨137, false, (8867/15625)⟩, ⟨67, true, (20953/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [43, 57, 59, 62, 20, 19, 77], ⟨37, true, (150887/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [44, 58, 60, 63, 40, 37, 74], ⟨237, true, (127203/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [45, 59, 61, 64, 15, 67, 37], ⟨137, true, (175613/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [46, 60, 62, 65, 40, 36, 5], ⟨367, true, (111591/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [47, 61, 63, 66, 16, 36, 38], ⟨379, true, (45293/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [48, 62, 64, 67, 32, 31, 26], ⟨167, true, (2034/15625)⟩⟩, ⟨.polynomial 40, [5, 29, 73], ⟨34, true, (509153/1000000)⟩⟩, ⟨.polynomial 41, [36, 10, 71], ⟨13, true, (400457/1000000)⟩⟩]
def state64 : List Endpoint := [⟨13, true, (400457/1000000)⟩, ⟨34, true, (509153/1000000)⟩, ⟨167, true, (2034/15625)⟩, ⟨379, true, (45293/200000)⟩, ⟨367, true, (111591/500000)⟩, ⟨137, true, (175613/500000)⟩, ⟨237, true, (127203/500000)⟩, ⟨37, true, (150887/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 75, [11, 15, 2], ⟨17, true, (73181/200000)⟩⟩, ⟨.polynomial 0, [7, 81, 76], ⟨234, true, (220203/500000)⟩⟩, ⟨.polynomial 44, [34, 78, 19], ⟨249, true, (511493/1000000)⟩⟩, ⟨.polynomial 45, [82, 79, 12], ⟨259, true, (330163/1000000)⟩⟩, ⟨.polynomial 46, [79, 9, 34], ⟨134, true, (605703/1000000)⟩⟩, ⟨.polynomial 47, [80, 9, 13], ⟨346, true, (52111/125000)⟩⟩, ⟨.polynomial 48, [81, 9, 19], ⟨349, true, (45547/100000)⟩⟩, ⟨.polynomial 66, [97, 32, 96, 8, 71], ⟨24, true, (51197/250000)⟩⟩]
def state65 : List Endpoint := [⟨24, true, (51197/250000)⟩, ⟨349, true, (45547/100000)⟩, ⟨346, true, (52111/125000)⟩, ⟨134, true, (605703/1000000)⟩, ⟨259, true, (330163/1000000)⟩, ⟨249, true, (511493/1000000)⟩, ⟨234, true, (220203/500000)⟩, ⟨17, true, (73181/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨24, true, (51197/250000)⟩, ⟨349, true, (45547/100000)⟩, ⟨346, true, (52111/125000)⟩, ⟨134, true, (605703/1000000)⟩, ⟨259, true, (330163/1000000)⟩, ⟨249, true, (511493/1000000)⟩, ⟨234, true, (220203/500000)⟩, ⟨17, true, (73181/200000)⟩, ⟨13, true, (400457/1000000)⟩, ⟨34, true, (509153/1000000)⟩, ⟨379, true, (45293/200000)⟩, ⟨137, true, (175613/500000)⟩, ⟨237, true, (127203/500000)⟩, ⟨467, true, (50353/500000)⟩, ⟨16, true, (32741/250000)⟩, ⟨579, true, (143981/1000000)⟩, ⟨137, false, (8867/15625)⟩, ⟨169, true, (97031/1000000)⟩, ⟨123, true, (54991/125000)⟩, ⟨345, true, (158549/500000)⟩, ⟨248, true, (207907/500000)⟩, ⟨45, true, (100651/250000)⟩, ⟨35, true, (554871/1000000)⟩, ⟨47, true, (114379/1000000)⟩, ⟨246, true, (40129/200000)⟩, ⟨258, true, (443359/1000000)⟩, ⟨357, true, (65549/500000)⟩, ⟨149, true, (21211/200000)⟩, ⟨459, false, (249/1000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 19, 20, 22, 26, 27, 30, 31, 33, 35, 39, 40, 41, 46, 47, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 50, [6, 50, 18, 19, 31], ⟨235, true, (425297/1000000)⟩⟩, ⟨.polynomial 51, [19, 49, 58, 12, 30], ⟨138, true, (155229/1000000)⟩⟩, ⟨.polynomial 4, [21, 51, 4, 52, 33], ⟨356, true, (285573/1000000)⟩⟩, ⟨.polynomial 53, [53, 51, 29, 1, 19], ⟨358, true, (61331/500000)⟩⟩, ⟨.polynomial 67, [4, 50, 25, 24, 42], ⟨245, true, (74551/250000)⟩⟩, ⟨.polynomial 54, [61, 6, 10, 57, 42], ⟨479, true, (2129/15625)⟩⟩, ⟨.polynomial 76, [31, 51, 10, 52, 40], ⟨589, true, (100813/500000)⟩⟩, ⟨.polynomial 77, [15, 34, 65, 10, 46], ⟨139, true, (131211/1000000)⟩⟩]
def state66 : List Endpoint := [⟨139, true, (131211/1000000)⟩, ⟨589, true, (100813/500000)⟩, ⟨479, true, (2129/15625)⟩, ⟨245, true, (74551/250000)⟩, ⟨358, true, (61331/500000)⟩, ⟨356, true, (285573/1000000)⟩, ⟨138, true, (155229/1000000)⟩, ⟨235, true, (425297/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [50, 17, 56, 29, 4, 31, 46], ⟨357, true, (131241/1000000)⟩⟩, ⟨.polynomial 59, [15, 23, 12, 71, 27, 69, 42], ⟨36, true, (707/4000)⟩⟩, ⟨.polynomial 78, [56, 72, 35, 70, 30, 69, 44], ⟨68, true, (160049/1000000)⟩⟩, ⟨.polynomial 73, [60, 16, 28, 17, 3, 35, 44], ⟨369, true, (66531/500000)⟩⟩, ⟨.polynomial 60, [15, 65, 61, 17, 14, 66, 47], ⟨146, true, (189471/1000000)⟩⟩, ⟨.polynomial 79, [55, 14, 6, 65, 28, 64, 45], ⟨789, true, (99/625)⟩⟩, ⟨.polynomial 14, [35, 63, 73, 17, 74, 64, 55], ⟨456, true, (108359/500000)⟩⟩, ⟨.polynomial 22, [80, 62, 37, 71, 79, 67, 51], ⟨47, true, (4579/40000)⟩⟩]
def state67 : List Endpoint := [⟨47, true, (4579/40000)⟩, ⟨456, true, (108359/500000)⟩, ⟨789, true, (99/625)⟩, ⟨146, true, (189471/1000000)⟩, ⟨369, true, (66531/500000)⟩, ⟨68, true, (160049/1000000)⟩, ⟨36, true, (707/4000)⟩, ⟨357, true, (131241/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 25, [25, 58, 37, 64, 38, 60, 48], ⟨78, true, (145001/500000)⟩⟩, ⟨.polynomial 68, [23, 59, 12, 65, 16, 61, 49], ⟨278, true, (230143/1000000)⟩⟩, ⟨.polynomial 80, [3, 66, 15, 62, 20, 60, 50], ⟨678, true, (22719/125000)⟩⟩, ⟨.polynomial 28, [9, 33, 68], ⟨13, true, (200357/500000)⟩⟩, ⟨.polynomial 81, [4, 3, 64], ⟨48, true, (497477/1000000)⟩⟩, ⟨.polynomial 64, [77, 3, 65], ⟨248, true, (416143/1000000)⟩⟩, ⟨.polynomial 33, [74, 13, 69], ⟨345, true, (317241/1000000)⟩⟩, ⟨.polynomial 35, [75, 33, 17], ⟨349, true, (455721/1000000)⟩⟩]
def state68 : List Endpoint := [⟨349, true, (455721/1000000)⟩, ⟨345, true, (317241/1000000)⟩, ⟨248, true, (416143/1000000)⟩, ⟨48, true, (497477/1000000)⟩, ⟨13, true, (200357/500000)⟩, ⟨678, true, (22719/125000)⟩, ⟨278, true, (230143/1000000)⟩, ⟨78, true, (145001/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨349, true, (455721/1000000)⟩, ⟨345, true, (317241/1000000)⟩, ⟨248, true, (416143/1000000)⟩, ⟨48, true, (497477/1000000)⟩, ⟨13, true, (200357/500000)⟩, ⟨678, true, (22719/125000)⟩, ⟨78, true, (145001/500000)⟩, ⟨789, true, (99/625)⟩, ⟨146, true, (189471/1000000)⟩, ⟨369, true, (66531/500000)⟩, ⟨68, true, (160049/1000000)⟩, ⟨36, true, (707/4000)⟩, ⟨357, true, (131241/1000000)⟩, ⟨479, true, (2129/15625)⟩, ⟨235, true, (425297/1000000)⟩, ⟨24, true, (51197/250000)⟩, ⟨346, true, (52111/125000)⟩, ⟨259, true, (330163/1000000)⟩, ⟨234, true, (220203/500000)⟩, ⟨17, true, (73181/200000)⟩, ⟨237, true, (127203/500000)⟩, ⟨467, true, (50353/500000)⟩, ⟨16, true, (32741/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 18, 23, 24, 26, 28, 30, 31, 36, 37, 38, 52, 54, 59, 61, 63, 64, 66, 67, 68, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 82, [21, 31, 5], ⟨468, true, (187729/500000)⟩⟩, ⟨.polynomial 83, [32, 14, 8], ⟨489, true, (48457/125000)⟩⟩, ⟨.polynomial 36, [20], ⟨123, true, (220203/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [30, 11, 25, 45, 50, 21, 0], ⟨236, true, (19633/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [30, 40, 43, 24, 48, 15, 46], ⟨67, true, (104801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [30, 14, 42, 1, 50, 9, 46], ⟨16, true, (26201/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [30, 35, 37, 39, 21, 52, 49], ⟨27, true, (81919/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [31, 36, 38, 40, 25, 21, 47], ⟨237, true, (7959/31250)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (7959/31250)⟩, ⟨27, true, (81919/500000)⟩, ⟨16, true, (26201/200000)⟩, ⟨67, true, (104801/1000000)⟩, ⟨236, true, (19633/100000)⟩, ⟨123, true, (220203/500000)⟩, ⟨489, true, (48457/125000)⟩, ⟨468, true, (187729/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-200357/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-497477/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-220203/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-220203/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-416143/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-330163/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((682759/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-455721/1000000),[])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((721/1000),[]), (1,[3, 10])]
def factor10 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-48457/125000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-187729/500000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-26201/200000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-160049/1000000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-7959/31250),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-73181/200000),[])]
def factor18 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-145001/500000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-52111/125000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-104801/1000000),[])]
def factor22 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-131241/1000000),[])]
def factor27 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation37
def terms : SignedPoly := earSupportTerms (5,0,2,7,4) true (38303721/25000000)
end CoordinateRelation37
def factor37 : Polynomial := [((-218567951268491/251000000000000),[4, 9]), ((218567951268491/251000000000000),[3, 4]), ((-166001407571509/251000000000000),[9]), ((218567951268491/251000000000000),[8]), ((-218567951268491/251000000000000),[]), ((166001407571509/251000000000000),[3, 8]), ((38303721/25000000),[0]), ((-38303721/25000000),[0, 8])]
def factor38 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (200357/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((200357/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (497477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((497477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (220203/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((220203/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (220203/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((220203/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (416143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((416143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (330163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((330163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨345, true, (317241/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((317241/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (455721/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((455721/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (48457/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((48457/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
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
  · have he := hb (⟨468, true, (187729/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((187729/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (26201/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((26201/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (160049/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((160049/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (7959/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((7959/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (73181/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((73181/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (145001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((145001/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (52111/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((52111/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (104801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((104801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (131241/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((131241/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 5 0 2 7 4 true (2641/5000) (4047/10000) (3049/10000) (38303721/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨25, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,7) true (4047/10000) (81919/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (81919/500000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨247, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.terms) hs (by decide +kernel) hr
    have hU := hb (⟨45, false, (166001407571509/251000000000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((166001407571509/251000000000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,5,7)) :=
      Bracket.read_sound (b := (4,5,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,5,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor37
    norm_num [CoordinateRelation37.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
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

def terminalBox : Box := [((18073/125000),(155633/500000)), ((34011/250000),(43863/200000)), ((86491/125000),(775199/1000000)), ((310491/500000),(332389/500000)), ((310491/500000),(332389/500000)), ((661501/1000000),(828183/1000000)), ((43301/200000),(439901/1000000)), ((30899/100000),(546419/1000000)), ((185413/250000),(865839/1000000)), ((413507/1000000),(118219/200000)), ((438057/500000),1), ((4547/31250),(167301/1000000)), ((34011/250000),(26213/62500)), ((211/250),1)]

def box0 : Box := [((31/251),(104829/250000)), ((31/251),(374031/1000000)), ((625969/1000000),(220/251)), ((310491/500000),(220/251)), ((529671/1000000),(220/251)), ((584877/1000000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((702049/1000000),1), ((31/251),(189509/500000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(104829/250000)⟩, ⟨0,2,true,(106433/200000)⟩, ⟨0,5,true,(145171/250000)⟩, ⟨1,3,true,(310491/500000)⟩, ⟨1,11,false,(189509/500000)⟩, ⟨2,1,false,(374031/1000000)⟩, ⟨2,2,true,(625969/1000000)⟩, ⟨3,5,true,(584877/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(104829/250000)), ((31/251),(374031/1000000)), ((625969/1000000),(220/251)), ((310491/500000),(220/251)), ((529671/1000000),(332389/500000)), ((584877/1000000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((784777/1000000),1), ((31/251),(339809/1000000)), ((31/251),(260239/500000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(721793/1000000)⟩, ⟨5,12,false,(136583/250000)⟩, ⟨6,10,true,(784777/1000000)⟩, ⟨7,4,false,(717421/1000000)⟩, ⟨8,12,false,(532769/1000000)⟩, ⟨9,4,false,(332389/500000)⟩, ⟨9,11,false,(339809/1000000)⟩, ⟨10,12,false,(260239/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(104829/250000)), ((31/251),(374031/1000000)), ((625969/1000000),(220/251)), ((310491/500000),(220/251)), ((529671/1000000),(332389/500000)), ((584877/1000000),(828183/1000000)), ((185907/1000000),(60247/125000)), ((141777/500000),(546419/1000000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((784777/1000000),1), ((31/251),(339809/1000000)), ((31/251),(440749/1000000)), ((801897/1000000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(828183/1000000)⟩, ⟨11,12,false,(440749/1000000)⟩, ⟨11,13,true,(801897/1000000)⟩, ⟨12,6,false,(7834/15625)⟩, ⟨13,6,true,(185907/1000000)⟩, ⟨14,6,false,(60247/125000)⟩, ⟨14,7,false,(546419/1000000)⟩, ⟨15,7,true,(141777/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(410719/1000000)), ((31/251),(374031/1000000)), ((625969/1000000),(220/251)), ((310491/500000),(220/251)), ((529671/1000000),(332389/500000)), ((584877/1000000),(828183/1000000)), ((185907/1000000),(477859/1000000)), ((30899/100000),(546419/1000000)), ((129813/250000),(865839/1000000)), ((413507/1000000),(161721/250000)), ((784777/1000000),1), ((31/251),(339809/1000000)), ((31/251),(440749/1000000)), ((801897/1000000),1)]
def cutGroup3 : List Cut := [⟨16,9,true,(84559/250000)⟩, ⟨17,0,false,(410719/1000000)⟩, ⟨17,8,true,(129813/250000)⟩, ⟨18,8,false,(865839/1000000)⟩, ⟨19,9,true,(413507/1000000)⟩, ⟨20,6,false,(477859/1000000)⟩, ⟨21,7,true,(76703/250000)⟩, ⟨22,7,true,(30899/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(410719/1000000)), ((31/251),(374031/1000000)), ((625969/1000000),(220/251)), ((310491/500000),(828183/1000000)), ((529671/1000000),(332389/500000)), ((310491/500000),(828183/1000000)), ((43301/200000),(439901/1000000)), ((30899/100000),(546419/1000000)), ((185413/250000),(865839/1000000)), ((413507/1000000),(636229/1000000)), ((784777/1000000),1), ((31/251),(339809/1000000)), ((31/251),(440749/1000000)), ((801897/1000000),1)]
def cutGroup4 : List Cut := [⟨23,8,true,(643117/1000000)⟩, ⟨23,9,false,(636229/1000000)⟩, ⟨24,6,false,(439901/1000000)⟩, ⟨25,6,true,(43301/200000)⟩, ⟨26,8,true,(347971/500000)⟩, ⟨27,8,true,(185413/250000)⟩, ⟨28,3,false,(828183/1000000)⟩, ⟨28,5,true,(310491/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(410719/1000000)), ((5279/40000),(75017/250000)), ((625969/1000000),(34721/40000)), ((310491/500000),(332389/500000)), ((310491/500000),(332389/500000)), ((310491/500000),(828183/1000000)), ((43301/200000),(439901/1000000)), ((30899/100000),(546419/1000000)), ((185413/250000),(865839/1000000)), ((413507/1000000),(636229/1000000)), ((784777/1000000),1), ((31/251),(339809/1000000)), ((5279/40000),(26213/62500)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨29,13,true,(211/250)⟩, ⟨30,2,false,(34721/40000)⟩, ⟨31,12,false,(26213/62500)⟩, ⟨32,12,true,(5279/40000)⟩, ⟨33,1,true,(5279/40000)⟩, ⟨34,3,false,(332389/500000)⟩, ⟨34,4,true,(310491/500000)⟩, ⟨35,1,false,(75017/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((18073/125000),(155633/500000)), ((34011/250000),(75017/250000)), ((625969/1000000),(775199/1000000)), ((310491/500000),(332389/500000)), ((310491/500000),(332389/500000)), ((661501/1000000),(828183/1000000)), ((43301/200000),(439901/1000000)), ((30899/100000),(546419/1000000)), ((185413/250000),(865839/1000000)), ((413507/1000000),(118219/200000)), ((438057/500000),1), ((31/251),(339809/1000000)), ((5279/40000),(26213/62500)), ((211/250),1)]
def cutGroup6 : List Cut := [⟨35,10,true,(831907/1000000)⟩, ⟨36,2,false,(775199/1000000)⟩, ⟨37,9,false,(118219/200000)⟩, ⟨38,0,true,(18073/125000)⟩, ⟨39,1,true,(34011/250000)⟩, ⟨0,0,false,(155633/500000)⟩, ⟨0,5,true,(661501/1000000)⟩, ⟨1,10,true,(438057/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨1,11,false,(167301/1000000)⟩, ⟨40,12,true,(34011/250000)⟩, ⟨41,1,false,(43863/200000)⟩, ⟨41,2,true,(86491/125000)⟩, ⟨41,11,true,(4547/31250)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor2.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor2 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  exact coordinate_false p hbox hs hstate69


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmpmm
