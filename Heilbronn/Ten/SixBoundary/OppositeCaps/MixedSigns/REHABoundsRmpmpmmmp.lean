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

/-! The scalar contradiction of the HA/RE route BoundsRmpmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmmmp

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,9,2) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨149, false, (470329/1000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((470329/1000000))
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,1,9) false (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((141208199/251000000))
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
    cap_seed hs (0,2,9) true (5775691748963/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5775691748963/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (171067582710683/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((171067582710683/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (5,4,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.2
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 5 4 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 57, 51], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [69, 56, 67, 62, 19], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [61, 57, 60, 59, 18], ⟨68, true, (68411/500000)⟩⟩, ⟨.polynomial 3, [66, 37, 65, 40, 8], ⟨37, true, (85847/500000)⟩⟩, ⟨.polynomial 4, [53, 39, 52, 43, 8], ⟨235, true, (257411/1000000)⟩⟩, ⟨.polynomial 5, [54, 39, 0, 42, 10], ⟨237, true, (53033/500000)⟩⟩, ⟨.polynomial 6, [44, 40, 43, 41, 11], ⟨137, true, (209467/1000000)⟩⟩, ⟨.polynomial 7, [56, 37, 53, 46, 11], ⟨245, true, (41583/200000)⟩⟩]
def state0 : List Endpoint := [⟨245, true, (41583/200000)⟩, ⟨137, true, (209467/1000000)⟩, ⟨237, true, (53033/500000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨37, true, (85847/500000)⟩, ⟨68, true, (68411/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨568, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [54, 45, 53, 46, 20], ⟨147, true, (149273/1000000)⟩⟩, ⟨.polynomial 9, [1, 33, 53, 36, 11], ⟨259, true, (13509/125000)⟩⟩, ⟨.polynomial 10, [49, 34, 45, 37, 12], ⟨359, true, (159901/1000000)⟩⟩, ⟨.polynomial 11, [9, 44, 66, 58, 18], ⟨38, true, (28241/250000)⟩⟩, ⟨.polynomial 12, [67, 34, 9, 35, 11], ⟨78, true, (1119/10000)⟩⟩, ⟨.polynomial 13, [61, 72, 45, 80, 56, 76, 28], ⟨236, true, (97733/1000000)⟩⟩, ⟨.polynomial 14, [49, 55, 38, 0, 3, 57, 17], ⟨256, true, (21223/200000)⟩⟩, ⟨.polynomial 15, [75, 47, 72, 53, 74, 50, 32], ⟨456, true, (188587/1000000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (188587/1000000)⟩, ⟨256, true, (21223/200000)⟩, ⟨236, true, (97733/1000000)⟩, ⟨78, true, (1119/10000)⟩, ⟨38, true, (28241/250000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨259, true, (13509/125000)⟩, ⟨147, true, (149273/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 9, 68, 51, 72, 48, 33], ⟨567, true, (143467/1000000)⟩⟩, ⟨.polynomial 17, [83, 43, 72, 62, 15, 46, 24], ⟨47, true, (60563/500000)⟩⟩, ⟨.polynomial 18, [82, 75, 3], ⟨25, true, (58423/200000)⟩⟩, ⟨.polynomial 19, [15, 1, 56], ⟨34, true, (19291/50000)⟩⟩, ⟨.polynomial 20, [79, 77, 4], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 21, [3, 8, 47], ⟨48, true, (163013/500000)⟩⟩, ⟨.polynomial 22, [16, 67, 59], ⟨234, true, (146033/500000)⟩⟩, ⟨.polynomial 23, [6, 46, 45], ⟨568, true, (329467/1000000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (329467/1000000)⟩, ⟨234, true, (146033/500000)⟩, ⟨48, true, (163013/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (19291/50000)⟩, ⟨25, true, (58423/200000)⟩, ⟨47, true, (60563/500000)⟩, ⟨567, true, (143467/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [1], ⟨123, true, (146033/500000)⟩⟩, ⟨.polynomial 25, [64], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [47, 11, 83, 90, 79, 68, 50], ⟨169, true, (5919/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [43, 11, 84, 86, 5, 82], ⟨68, true, (28687/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [44, 12, 85, 87, 96, 5, 23], ⟨236, true, (144111/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [45, 13, 86, 88, 48, 34], ⟨346, false, (166121/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [46, 14, 87, 89, 44, 31], ⟨468, false, (298097/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [47, 15, 88, 90, 44, 59], ⟨568, false, (616913/1000000)⟩⟩]
def state3 : List Endpoint := [⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨346, false, (166121/250000)⟩, ⟨236, true, (144111/1000000)⟩, ⟨68, true, (28687/200000)⟩, ⟨169, true, (5919/50000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (146033/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [46, 58, 19, 14, 100, 9, 79], ⟨237, true, (61291/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [43, 65, 76, 4, 23, 22, 57], ⟨569, true, (2091/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [43, 60, 74, 79, 15, 13, 89], ⟨57, true, (180183/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [44, 61, 75, 80, 99, 94, 7], ⟨67, true, (50053/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [45, 62, 76, 81, 21, 20, 12], ⟨567, true, (149209/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [43, 10, 78, 80, 4, 30, 68], ⟨367, true, (118477/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [44, 11, 79, 81, 83, 29, 63], ⟨467, true, (51151/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [44, 68, 73, 76, 19, 101], ⟨37, true, (181023/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (181023/1000000)⟩, ⟨467, true, (51151/500000)⟩, ⟨367, true, (118477/1000000)⟩, ⟨567, true, (149209/1000000)⟩, ⟨67, true, (50053/500000)⟩, ⟨57, true, (180183/500000)⟩, ⟨569, true, (2091/20000)⟩, ⟨237, true, (61291/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (181023/1000000)⟩, ⟨467, true, (51151/500000)⟩, ⟨367, true, (118477/1000000)⟩, ⟨567, true, (149209/1000000)⟩, ⟨67, true, (50053/500000)⟩, ⟨57, true, (180183/500000)⟩, ⟨569, true, (2091/20000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨346, false, (166121/250000)⟩, ⟨236, true, (144111/1000000)⟩, ⟨68, true, (28687/200000)⟩, ⟨169, true, (5919/50000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (146033/500000)⟩, ⟨234, true, (146033/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨25, true, (58423/200000)⟩, ⟨47, true, (60563/500000)⟩, ⟨38, true, (28241/250000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 28, 29, 40, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 90, 93, 94, 95, 97, 99, 102, 104, 105, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [25, 43, 47, 50, 14, 58, 56], ⟨127, true, (348257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [10, 2, 3, 51, 21, 43, 7], ⟨579, true, (26229/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [10, 39, 43, 3, 17, 12, 61], ⟨237, true, (16503/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [10, 40, 41, 6, 66, 14], ⟨78, true, (126243/1000000)⟩⟩, ⟨.polynomial 26, [20, 40], ⟨245, true, (118279/500000)⟩⟩, ⟨.polynomial 27, [9, 42], ⟨58, true, (174989/250000)⟩⟩, ⟨.polynomial 28, [6, 24, 56], ⟨34, true, (395149/1000000)⟩⟩, ⟨.polynomial 29, [25, 3, 48], ⟨48, true, (340369/1000000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (340369/1000000)⟩, ⟨34, true, (395149/1000000)⟩, ⟨58, true, (174989/250000)⟩, ⟨245, true, (118279/500000)⟩, ⟨78, true, (126243/1000000)⟩, ⟨237, true, (16503/125000)⟩, ⟨579, true, (26229/250000)⟩, ⟨127, true, (348257/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [5, 65, 58], ⟨234, true, (39753/125000)⟩⟩, ⟨.polynomial 31, [19, 64, 54], ⟨123, true, (330111/1000000)⟩⟩, ⟨.polynomial 32, [65, 64, 22], ⟨129, true, (15219/50000)⟩⟩, ⟨.polynomial 1, [80, 5, 28, 30, 45], ⟨28, true, (27979/250000)⟩⟩, ⟨.polynomial 2, [77, 6, 4, 76, 44], ⟨68, true, (146289/1000000)⟩⟩, ⟨.polynomial 3, [6, 60, 79, 63, 38], ⟨37, true, (45717/250000)⟩⟩, ⟨.polynomial 4, [5, 62, 4, 66, 38], ⟨235, true, (148631/500000)⟩⟩, ⟨.polynomial 9, [10, 54, 71, 57, 37], ⟨259, true, (14217/125000)⟩⟩]
def state6 : List Endpoint := [⟨259, true, (14217/125000)⟩, ⟨235, true, (148631/500000)⟩, ⟨37, true, (45717/250000)⟩, ⟨68, true, (146289/1000000)⟩, ⟨28, true, (27979/250000)⟩, ⟨129, true, (15219/50000)⟩, ⟨123, true, (330111/1000000)⟩, ⟨234, true, (39753/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [6, 55, 5, 64, 44], ⟨139, true, (232257/1000000)⟩⟩, ⟨.polynomial 34, [68, 56, 0, 61, 30], ⟨149, true, (54053/500000)⟩⟩, ⟨.polynomial 11, [6, 64, 12, 77, 45], ⟨38, true, (29141/250000)⟩⟩, ⟨.polynomial 12, [13, 56, 6, 57, 26], ⟨78, true, (127571/1000000)⟩⟩, ⟨.polynomial 14, [68, 74, 59, 30, 40, 75, 43], ⟨256, true, (22473/200000)⟩⟩, ⟨.polynomial 35, [73, 20, 65, 18, 69, 78, 45], ⟨257, true, (92829/500000)⟩⟩, ⟨.polynomial 36, [80, 42, 4, 7, 11, 74, 35], ⟨249, true, (279823/1000000)⟩⟩, ⟨.polynomial 15, [39, 68, 87, 74, 88, 71, 56], ⟨456, true, (25257/125000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (25257/125000)⟩, ⟨249, true, (279823/1000000)⟩, ⟨257, true, (92829/500000)⟩, ⟨256, true, (22473/200000)⟩, ⟨78, true, (127571/1000000)⟩, ⟨38, true, (29141/250000)⟩, ⟨149, true, (54053/500000)⟩, ⟨139, true, (232257/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 17, [41, 65, 18, 81, 12, 67, 51], ⟨47, true, (124249/1000000)⟩⟩, ⟨.polynomial 18, [92, 89, 4], ⟨25, true, (59673/200000)⟩⟩, ⟨.polynomial 19, [12, 1, 76], ⟨34, true, (400117/1000000)⟩⟩, ⟨.polynomial 20, [92, 91, 3], ⟨45, true, (48507/125000)⟩⟩, ⟨.polynomial 21, [3, 8, 69], ⟨48, true, (17241/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [65, 8, 93, 96, 90, 18, 68], ⟨169, true, (121843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [65, 84, 90, 97, 35, 8, 28], ⟨567, true, (82231/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 7, 95, 96, 2, 25], ⟨68, true, (29383/200000)⟩⟩]
def state8 : List Endpoint := [⟨68, true, (29383/200000)⟩, ⟨567, true, (82231/500000)⟩, ⟨169, true, (121843/1000000)⟩, ⟨48, true, (17241/50000)⟩, ⟨45, true, (48507/125000)⟩, ⟨34, true, (400117/1000000)⟩, ⟨25, true, (59673/200000)⟩, ⟨47, true, (124249/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨68, true, (29383/200000)⟩, ⟨567, true, (82231/500000)⟩, ⟨169, true, (121843/1000000)⟩, ⟨45, true, (48507/125000)⟩, ⟨34, true, (400117/1000000)⟩, ⟨25, true, (59673/200000)⟩, ⟨47, true, (124249/1000000)⟩, ⟨456, true, (25257/125000)⟩, ⟨249, true, (279823/1000000)⟩, ⟨38, true, (29141/250000)⟩, ⟨259, true, (14217/125000)⟩, ⟨235, true, (148631/500000)⟩, ⟨123, true, (330111/1000000)⟩, ⟨234, true, (39753/125000)⟩, ⟨58, true, (174989/250000)⟩, ⟨237, true, (16503/125000)⟩, ⟨467, true, (51151/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨149, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 9, 13, 16, 17, 22, 23, 26, 29, 33, 39, 40, 45, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [31, 7, 62, 63, 67, 13, 11], ⟨236, true, (30673/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [31, 50, 57, 16, 11, 21, 42], ⟨579, true, (105349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [30, 42, 54, 58, 7, 5, 16], ⟨57, true, (45949/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [31, 43, 55, 59, 68, 66, 3], ⟨67, true, (100597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [28, 46, 50, 53, 8, 68], ⟨37, true, (3677/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [29, 47, 51, 54, 17, 62, 60], ⟨127, true, (371257/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [24, 42, 46, 22, 19, 5, 64], ⟨237, true, (137517/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [24, 43, 44, 8, 21, 7], ⟨78, true, (63833/500000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (63833/500000)⟩, ⟨237, true, (137517/1000000)⟩, ⟨127, true, (371257/1000000)⟩, ⟨37, true, (3677/20000)⟩, ⟨67, true, (100597/1000000)⟩, ⟨57, true, (45949/125000)⟩, ⟨579, true, (105349/1000000)⟩, ⟨236, true, (30673/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [4, 44], ⟨58, true, (700447/1000000)⟩⟩, ⟨.polynomial 28, [4, 15, 58], ⟨34, true, (401099/1000000)⟩⟩, ⟨.polynomial 29, [16, 2, 50], ⟨48, true, (68983/200000)⟩⟩, ⟨.polynomial 30, [4, 67, 60], ⟨234, true, (323517/1000000)⟩⟩, ⟨.polynomial 31, [11, 66, 56], ⟨123, true, (67873/200000)⟩⟩, ⟨.polynomial 32, [67, 66, 15], ⟨129, true, (307843/1000000)⟩⟩, ⟨.polynomial 1, [81, 5, 19, 23, 47], ⟨28, true, (113999/1000000)⟩⟩, ⟨.polynomial 2, [78, 6, 4, 77, 46], ⟨68, true, (73499/500000)⟩⟩]
def state10 : List Endpoint := [⟨68, true, (73499/500000)⟩, ⟨28, true, (113999/1000000)⟩, ⟨129, true, (307843/1000000)⟩, ⟨123, true, (67873/200000)⟩, ⟨234, true, (323517/1000000)⟩, ⟨48, true, (68983/200000)⟩, ⟨34, true, (401099/1000000)⟩, ⟨58, true, (700447/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 3, [6, 62, 80, 65, 40], ⟨37, true, (46011/250000)⟩⟩, ⟨.polynomial 4, [5, 64, 4, 68, 40], ⟨235, true, (303527/1000000)⟩⟩, ⟨.polynomial 33, [5, 56, 4, 65, 45], ⟨139, true, (117759/500000)⟩⟩, ⟨.polynomial 34, [69, 57, 0, 62, 38], ⟨149, true, (13583/125000)⟩⟩, ⟨.polynomial 11, [5, 65, 11, 78, 46], ⟨38, true, (58661/500000)⟩⟩, ⟨.polynomial 12, [12, 57, 5, 58, 38], ⟨78, true, (15969/125000)⟩⟩, ⟨.polynomial 37, [30, 60, 8, 63, 43], ⟨259, true, (116201/1000000)⟩⟩, ⟨.polynomial 14, [70, 76, 61, 22, 43, 77, 45], ⟨256, true, (113613/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (113613/1000000)⟩, ⟨259, true, (116201/1000000)⟩, ⟨78, true, (15969/125000)⟩, ⟨38, true, (58661/500000)⟩, ⟨149, true, (13583/125000)⟩, ⟨139, true, (117759/500000)⟩, ⟨235, true, (303527/1000000)⟩, ⟨37, true, (46011/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [75, 18, 67, 17, 71, 80, 47], ⟨257, true, (96877/500000)⟩⟩, ⟨.polynomial 36, [82, 45, 5, 7, 11, 76, 44], ⟨249, true, (282337/1000000)⟩⟩, ⟨.polynomial 15, [29, 70, 88, 76, 89, 73, 58], ⟨456, true, (101977/500000)⟩⟩, ⟨.polynomial 17, [32, 67, 18, 83, 12, 69, 53], ⟨47, true, (62621/500000)⟩⟩, ⟨.polynomial 18, [93, 90, 4], ⟨25, true, (299613/1000000)⟩⟩, ⟨.polynomial 19, [12, 1, 78], ⟨34, true, (201143/500000)⟩⟩, ⟨.polynomial 20, [93, 92, 3], ⟨45, true, (194977/500000)⟩⟩, ⟨.polynomial 21, [3, 9, 71], ⟨48, true, (172997/500000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (172997/500000)⟩, ⟨45, true, (194977/500000)⟩, ⟨34, true, (201143/500000)⟩, ⟨25, true, (299613/1000000)⟩, ⟨47, true, (62621/500000)⟩, ⟨456, true, (101977/500000)⟩, ⟨249, true, (282337/1000000)⟩, ⟨257, true, (96877/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [67, 8, 94, 97, 92, 18, 70], ⟨169, true, (30579/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [67, 86, 92, 98, 30, 8, 31], ⟨567, true, (5233/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 7, 96, 97, 2, 25], ⟨68, true, (147149/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [66, 8, 97, 98, 102, 23, 17], ⟨236, true, (155019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [66, 85, 92, 29, 13, 56, 77], ⟨579, true, (3303/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [65, 77, 89, 93, 8, 6, 28], ⟨57, true, (14753/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [66, 78, 90, 94, 103, 101, 3], ⟨67, true, (10063/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [63, 81, 85, 88, 9, 103], ⟨37, true, (184279/1000000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (184279/1000000)⟩, ⟨67, true, (10063/100000)⟩, ⟨57, true, (14753/40000)⟩, ⟨579, true, (3303/31250)⟩, ⟨236, true, (155019/1000000)⟩, ⟨68, true, (147149/1000000)⟩, ⟨567, true, (5233/31250)⟩, ⟨169, true, (30579/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨37, true, (184279/1000000)⟩, ⟨67, true, (10063/100000)⟩, ⟨57, true, (14753/40000)⟩, ⟨579, true, (3303/31250)⟩, ⟨236, true, (155019/1000000)⟩, ⟨68, true, (147149/1000000)⟩, ⟨567, true, (5233/31250)⟩, ⟨169, true, (30579/250000)⟩, ⟨45, true, (194977/500000)⟩, ⟨25, true, (299613/1000000)⟩, ⟨47, true, (62621/500000)⟩, ⟨249, true, (282337/1000000)⟩, ⟨38, true, (58661/500000)⟩, ⟨123, true, (67873/200000)⟩, ⟨234, true, (323517/1000000)⟩, ⟨58, true, (700447/1000000)⟩, ⟨467, true, (51151/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨149, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 19, 27, 28, 31, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [24, 42, 46, 49, 13, 57, 55], ⟨127, true, (94139/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [19, 37, 41, 17, 15, 5, 59], ⟨237, true, (17329/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [19, 38, 39, 8, 17, 7], ⟨78, true, (5111/40000)⟩⟩, ⟨.polynomial 27, [4, 39], ⟨58, true, (2189/3125)⟩⟩, ⟨.polynomial 28, [4, 14, 53], ⟨34, true, (402521/1000000)⟩⟩, ⟨.polynomial 29, [15, 2, 45], ⟨48, true, (346017/1000000)⟩⟩, ⟨.polynomial 30, [4, 62, 55], ⟨234, true, (40579/125000)⟩⟩, ⟨.polynomial 31, [11, 61, 51], ⟨123, true, (341019/1000000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (341019/1000000)⟩, ⟨234, true, (40579/125000)⟩, ⟨48, true, (346017/1000000)⟩, ⟨34, true, (402521/1000000)⟩, ⟨58, true, (2189/3125)⟩, ⟨78, true, (5111/40000)⟩, ⟨237, true, (17329/125000)⟩, ⟨127, true, (94139/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [62, 61, 15], ⟨129, true, (77079/250000)⟩⟩, ⟨.polynomial 1, [76, 5, 18, 21, 42], ⟨28, true, (28607/250000)⟩⟩, ⟨.polynomial 2, [73, 6, 4, 72, 41], ⟨68, true, (147157/1000000)⟩⟩, ⟨.polynomial 3, [6, 57, 75, 60, 35], ⟨37, true, (7373/40000)⟩⟩, ⟨.polynomial 4, [5, 59, 4, 63, 35], ⟨235, true, (38091/125000)⟩⟩, ⟨.polynomial 33, [5, 51, 4, 60, 40], ⟨139, true, (29501/125000)⟩⟩, ⟨.polynomial 34, [64, 52, 0, 57, 33], ⟨149, true, (27187/250000)⟩⟩, ⟨.polynomial 11, [5, 60, 11, 73, 41], ⟨38, true, (117471/1000000)⟩⟩]
def state15 : List Endpoint := [⟨38, true, (117471/1000000)⟩, ⟨149, true, (27187/250000)⟩, ⟨139, true, (29501/125000)⟩, ⟨235, true, (38091/125000)⟩, ⟨37, true, (7373/40000)⟩, ⟨68, true, (147157/1000000)⟩, ⟨28, true, (28607/250000)⟩, ⟨129, true, (77079/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 12, [12, 52, 5, 53, 33], ⟨78, true, (127781/1000000)⟩⟩, ⟨.polynomial 37, [28, 55, 8, 58, 38], ⟨259, true, (14599/125000)⟩⟩, ⟨.polynomial 14, [65, 71, 56, 22, 38, 72, 40], ⟨256, true, (28459/250000)⟩⟩, ⟨.polynomial 35, [70, 18, 62, 17, 66, 75, 42], ⟨257, true, (195597/1000000)⟩⟩, ⟨.polynomial 36, [77, 40, 5, 7, 11, 71, 39], ⟨249, true, (282737/1000000)⟩⟩, ⟨.polynomial 15, [29, 65, 83, 71, 84, 68, 53], ⟨456, true, (102111/500000)⟩⟩, ⟨.polynomial 17, [31, 62, 18, 78, 12, 64, 48], ⟨47, true, (62717/500000)⟩⟩, ⟨.polynomial 38, [70, 79, 78, 72, 15, 65, 52], ⟨147, true, (149361/1000000)⟩⟩]
def state16 : List Endpoint := [⟨147, true, (149361/1000000)⟩, ⟨47, true, (62717/500000)⟩, ⟨456, true, (102111/500000)⟩, ⟨249, true, (282737/1000000)⟩, ⟨257, true, (195597/1000000)⟩, ⟨256, true, (28459/250000)⟩, ⟨259, true, (14599/125000)⟩, ⟨78, true, (127781/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 18, [89, 86, 5], ⟨25, true, (74959/250000)⟩⟩, ⟨.polynomial 19, [13, 2, 74], ⟨34, true, (402759/1000000)⟩⟩, ⟨.polynomial 20, [89, 88, 4], ⟨45, true, (195111/500000)⟩⟩, ⟨.polynomial 21, [4, 10, 67], ⟨48, true, (69243/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [63, 9, 90, 93, 88, 19, 66], ⟨169, true, (6119/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 82, 88, 94, 31, 9, 32], ⟨567, true, (6729/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [61, 8, 92, 93, 2, 26], ⟨68, true, (29437/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [62, 9, 93, 94, 98, 24, 18], ⟨236, true, (9709/62500)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (9709/62500)⟩, ⟨68, true, (29437/200000)⟩, ⟨567, true, (6729/40000)⟩, ⟨169, true, (6119/50000)⟩, ⟨48, true, (69243/200000)⟩, ⟨45, true, (195111/500000)⟩, ⟨34, true, (402759/1000000)⟩, ⟨25, true, (74959/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨236, true, (9709/62500)⟩, ⟨68, true, (29437/200000)⟩, ⟨567, true, (6729/40000)⟩, ⟨169, true, (6119/50000)⟩, ⟨45, true, (195111/500000)⟩, ⟨34, true, (402759/1000000)⟩, ⟨25, true, (74959/250000)⟩, ⟨147, true, (149361/1000000)⟩, ⟨47, true, (62717/500000)⟩, ⟨249, true, (282737/1000000)⟩, ⟨259, true, (14599/125000)⟩, ⟨38, true, (117471/1000000)⟩, ⟨123, true, (341019/1000000)⟩, ⟨234, true, (40579/125000)⟩, ⟨58, true, (2189/3125)⟩, ⟨237, true, (17329/125000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨149, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 14, 16, 24, 25, 28, 30, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [27, 46, 53, 15, 10, 18, 38], ⟨579, true, (105779/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [26, 38, 50, 54, 7, 5, 15], ⟨57, true, (369027/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [27, 39, 51, 55, 64, 62, 3], ⟨67, true, (20127/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [26, 6, 53, 54, 56, 10, 39], ⟨467, true, (25579/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [26, 43, 47, 50, 9, 65], ⟨37, true, (184373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [27, 44, 48, 51, 17, 59, 57], ⟨127, true, (376883/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [23, 39, 43, 2, 19, 6, 61], ⟨237, true, (138857/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [23, 40, 41, 9, 21, 8], ⟨78, true, (63893/500000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (63893/500000)⟩, ⟨237, true, (138857/1000000)⟩, ⟨127, true, (376883/1000000)⟩, ⟨37, true, (184373/1000000)⟩, ⟨467, true, (25579/250000)⟩, ⟨67, true, (20127/200000)⟩, ⟨57, true, (369027/1000000)⟩, ⟨579, true, (105779/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [5, 41], ⟨58, true, (140097/200000)⟩⟩, ⟨.polynomial 28, [4, 17, 55], ⟨34, true, (402807/1000000)⟩⟩, ⟨.polynomial 30, [3, 63, 56], ⟨234, true, (324857/1000000)⟩⟩, ⟨.polynomial 31, [11, 62, 52], ⟨123, true, (10667/31250)⟩⟩, ⟨.polynomial 32, [63, 62, 15], ⟨129, true, (15419/50000)⟩⟩, ⟨.polynomial 1, [77, 4, 19, 24, 43], ⟨28, true, (114509/1000000)⟩⟩, ⟨.polynomial 3, [4, 57, 75, 60, 36], ⟨37, true, (92191/500000)⟩⟩, ⟨.polynomial 4, [4, 59, 3, 63, 36], ⟨235, true, (304967/1000000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (304967/1000000)⟩, ⟨37, true, (92191/500000)⟩, ⟨28, true, (114509/1000000)⟩, ⟨129, true, (15419/50000)⟩, ⟨123, true, (10667/31250)⟩, ⟨234, true, (324857/1000000)⟩, ⟨34, true, (402807/1000000)⟩, ⟨58, true, (140097/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 11, [2, 58, 7, 71, 40], ⟨38, true, (117499/1000000)⟩⟩, ⟨.polynomial 37, [26, 52, 4, 55, 36], ⟨259, true, (116883/1000000)⟩⟩, ⟨.polynomial 14, [62, 68, 53, 18, 36, 69, 38], ⟨256, true, (113879/1000000)⟩⟩, ⟨.polynomial 35, [67, 13, 59, 12, 63, 72, 40], ⟨257, true, (195733/1000000)⟩⟩, ⟨.polynomial 15, [24, 61, 79, 67, 80, 64, 49], ⟨456, true, (204259/1000000)⟩⟩, ⟨.polynomial 17, [27, 58, 12, 74, 7, 60, 45], ⟨47, true, (125469/1000000)⟩⟩, ⟨.polynomial 38, [66, 75, 74, 68, 10, 61, 48], ⟨147, true, (149401/1000000)⟩⟩, ⟨.polynomial 18, [85, 82, 4], ⟨25, true, (299879/1000000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (299879/1000000)⟩, ⟨147, true, (149401/1000000)⟩, ⟨47, true, (125469/1000000)⟩, ⟨456, true, (204259/1000000)⟩, ⟨257, true, (195733/1000000)⟩, ⟨256, true, (113879/1000000)⟩, ⟨259, true, (116883/1000000)⟩, ⟨38, true, (117499/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 19, [9, 2, 70], ⟨34, true, (402851/1000000)⟩⟩, ⟨.polynomial 20, [85, 84, 4], ⟨45, true, (390259/1000000)⟩⟩, ⟨.polynomial 21, [4, 18, 63], ⟨48, true, (69251/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [59, 8, 86, 89, 84, 14, 62], ⟨169, true, (122389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 78, 84, 90, 26, 8, 27], ⟨567, true, (84169/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [57, 8, 88, 89, 2, 20], ⟨68, true, (147191/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [58, 9, 89, 90, 94, 19, 14], ⟨236, true, (15541/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [58, 77, 84, 24, 13, 49, 69], ⟨579, true, (1653/15625)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (1653/15625)⟩, ⟨236, true, (15541/100000)⟩, ⟨68, true, (147191/1000000)⟩, ⟨567, true, (84169/500000)⟩, ⟨169, true, (122389/1000000)⟩, ⟨48, true, (69251/200000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨34, true, (402851/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨579, true, (1653/15625)⟩, ⟨236, true, (15541/100000)⟩, ⟨68, true, (147191/1000000)⟩, ⟨567, true, (84169/500000)⟩, ⟨169, true, (122389/1000000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨34, true, (402851/1000000)⟩, ⟨25, true, (299879/1000000)⟩, ⟨147, true, (149401/1000000)⟩, ⟨47, true, (125469/1000000)⟩, ⟨38, true, (117499/1000000)⟩, ⟨123, true, (10667/31250)⟩, ⟨234, true, (324857/1000000)⟩, ⟨58, true, (140097/200000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 15, 20, 21, 23, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [22, 33, 44, 48, 7, 5, 13], ⟨57, true, (46133/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [23, 34, 45, 49, 58, 56, 3], ⟨67, true, (25159/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [22, 6, 47, 48, 50, 10, 34], ⟨467, true, (102323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [22, 37, 41, 44, 9, 59], ⟨37, true, (184391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [23, 38, 42, 45, 15, 53, 51], ⟨127, true, (376947/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [20, 34, 38, 2, 17, 6, 55], ⟨237, true, (69451/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [20, 35, 36, 9, 19, 8], ⟨78, true, (127787/1000000)⟩⟩, ⟨.polynomial 27, [5, 36], ⟨58, true, (350243/500000)⟩⟩]
def state22 : List Endpoint := [⟨58, true, (350243/500000)⟩, ⟨78, true, (127787/1000000)⟩, ⟨237, true, (69451/500000)⟩, ⟨127, true, (376947/1000000)⟩, ⟨37, true, (184391/1000000)⟩, ⟨467, true, (102323/1000000)⟩, ⟨67, true, (25159/250000)⟩, ⟨57, true, (46133/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 28, [4, 17, 49], ⟨34, true, (20143/50000)⟩⟩, ⟨.polynomial 30, [3, 57, 50], ⟨234, true, (162451/500000)⟩⟩, ⟨.polynomial 31, [11, 56, 46], ⟨123, true, (34141/100000)⟩⟩, ⟨.polynomial 32, [57, 56, 15], ⟨129, true, (308389/1000000)⟩⟩, ⟨.polynomial 1, [71, 4, 19, 22, 38], ⟨28, true, (4581/40000)⟩⟩, ⟨.polynomial 3, [4, 51, 69, 54, 32], ⟨37, true, (184393/1000000)⟩⟩, ⟨.polynomial 4, [4, 53, 3, 57, 32], ⟨235, true, (61003/200000)⟩⟩, ⟨.polynomial 11, [2, 52, 7, 65, 36], ⟨38, true, (1836/15625)⟩⟩]
def state23 : List Endpoint := [⟨38, true, (1836/15625)⟩, ⟨235, true, (61003/200000)⟩, ⟨37, true, (184393/1000000)⟩, ⟨28, true, (4581/40000)⟩, ⟨129, true, (308389/1000000)⟩, ⟨123, true, (34141/100000)⟩, ⟨234, true, (162451/500000)⟩, ⟨34, true, (20143/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 14, [55, 61, 47, 17, 32, 62, 33], ⟨256, true, (3559/31250)⟩⟩, ⟨.polynomial 35, [60, 12, 52, 11, 56, 65, 35], ⟨257, true, (2447/12500)⟩⟩, ⟨.polynomial 15, [23, 54, 72, 60, 73, 57, 43], ⟨456, true, (40853/200000)⟩⟩, ⟨.polynomial 17, [26, 52, 11, 67, 6, 53, 40], ⟨47, true, (31369/250000)⟩⟩, ⟨.polynomial 38, [59, 68, 67, 61, 9, 54, 43], ⟨147, true, (14941/100000)⟩⟩, ⟨.polynomial 18, [78, 75, 4], ⟨25, true, (18743/62500)⟩⟩, ⟨.polynomial 19, [8, 2, 63], ⟨34, true, (402869/1000000)⟩⟩, ⟨.polynomial 20, [78, 77, 4], ⟨45, true, (78053/200000)⟩⟩]
def state24 : List Endpoint := [⟨45, true, (78053/200000)⟩, ⟨34, true, (402869/1000000)⟩, ⟨25, true, (18743/62500)⟩, ⟨147, true, (14941/100000)⟩, ⟨47, true, (31369/250000)⟩, ⟨456, true, (40853/200000)⟩, ⟨257, true, (2447/12500)⟩, ⟨256, true, (3559/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 21, [4, 17, 57], ⟨48, true, (346263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [53, 8, 79, 82, 77, 13, 56], ⟨169, true, (12239/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [53, 71, 77, 83, 25, 8, 26], ⟨567, true, (84179/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [51, 8, 81, 82, 4, 83], ⟨36, true, (131133/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [52, 9, 82, 83, 3, 20], ⟨68, true, (147193/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [53, 10, 83, 84, 88, 19, 14], ⟨236, true, (155423/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [50, 4, 75, 76, 78, 9, 62], ⟨467, true, (4093/40000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [46, 60, 64, 0, 21, 1, 81], ⟨237, true, (138911/1000000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (138911/1000000)⟩, ⟨467, true, (4093/40000)⟩, ⟨236, true, (155423/1000000)⟩, ⟨68, true, (147193/1000000)⟩, ⟨36, true, (131133/1000000)⟩, ⟨567, true, (84179/500000)⟩, ⟨169, true, (12239/100000)⟩, ⟨48, true, (346263/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨237, true, (138911/1000000)⟩, ⟨467, true, (4093/40000)⟩, ⟨236, true, (155423/1000000)⟩, ⟨68, true, (147193/1000000)⟩, ⟨36, true, (131133/1000000)⟩, ⟨567, true, (84179/500000)⟩, ⟨169, true, (12239/100000)⟩, ⟨45, true, (78053/200000)⟩, ⟨25, true, (18743/62500)⟩, ⟨38, true, (1836/15625)⟩, ⟨58, true, (350243/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨468, false, (298097/500000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 10, 16, 24, 46, 47, 48, 49, 50, 53, 56, 57, 58, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 82, 84, 85, 86, 87, 89, 90, 91] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [11, 21, 22, 5, 10, 3], ⟨78, true, (31947/250000)⟩⟩, ⟨.polynomial 39, [5, 40, 27], ⟨13, true, (317133/1000000)⟩⟩, ⟨.polynomial 30, [2, 38, 33], ⟨234, true, (324911/1000000)⟩⟩, ⟨.polynomial 31, [5, 38, 29], ⟨123, true, (341423/1000000)⟩⟩, ⟨.polynomial 32, [39, 38, 10], ⟨129, true, (30839/100000)⟩⟩, ⟨.polynomial 1, [49, 15, 13, 14, 24], ⟨28, true, (3579/31250)⟩⟩, ⟨.polynomial 4, [3, 35, 2, 39, 21], ⟨235, true, (12201/40000)⟩⟩, ⟨.polynomial 14, [36, 41, 30, 9, 20, 42, 21], ⟨256, true, (11389/100000)⟩⟩]
def state26 : List Endpoint := [⟨256, true, (11389/100000)⟩, ⟨235, true, (12201/40000)⟩, ⟨28, true, (3579/31250)⟩, ⟨129, true, (30839/100000)⟩, ⟨123, true, (341423/1000000)⟩, ⟨234, true, (324911/1000000)⟩, ⟨13, true, (317133/1000000)⟩, ⟨78, true, (31947/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [15, 34, 48, 40, 49, 37, 26], ⟨456, true, (102133/500000)⟩⟩, ⟨.polynomial 17, [17, 33, 19, 45, 3, 34, 25], ⟨47, true, (125477/1000000)⟩⟩, ⟨.polynomial 21, [0, 9, 34], ⟨48, true, (69253/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [31, 3, 51, 53, 49, 6, 34], ⟨169, true, (122391/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [29, 3, 52, 53, 56, 9, 5], ⟨236, true, (6217/40000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [25, 34, 37, 14, 10, 0, 50], ⟨237, true, (138913/1000000)⟩⟩, ⟨.polynomial 32, [49, 48, 2], ⟨129, true, (308391/1000000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (308391/1000000)⟩, ⟨237, true, (138913/1000000)⟩, ⟨236, true, (6217/40000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨48, true, (69253/200000)⟩, ⟨47, true, (125477/1000000)⟩, ⟨456, true, (102133/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-317133/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-69253/200000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-350243/500000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-308391/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-147193/1000000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-138913/1000000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-31947/250000),[])]
def factor11 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (317133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((317133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (69253/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((69253/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (350243/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((350243/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (308391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((308391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (147193/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((147193/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (138913/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((138913/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (31947/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((31947/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((123981/1000000),(505829/1000000)), ((62489/500000),(58117/125000)), ((66883/125000),(437511/500000)), ((530837/1000000),(86811/100000)), ((265403/500000),(437511/500000)), ((530837/1000000),(86811/100000)), ((62489/500000),(88509/200000)), ((135587/500000),(318921/500000)), ((312583/500000),(218761/250000)), ((251699/1000000),(637979/1000000)), ((202993/250000),1), ((123981/1000000),(454817/1000000)), ((42483/250000),(31657/55000)), ((182049/250000),1)]

def box0 : Box := [((31/251),(20587/40000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(217341/250000)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((808671/1000000),1), ((31/251),(455803/1000000)), ((32919/200000),(31657/55000)), ((724097/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(20587/40000)⟩, ⟨1,11,false,(53023/100000)⟩, ⟨2,10,true,(184221/250000)⟩, ⟨2,11,false,(455803/1000000)⟩, ⟨3,12,true,(32919/200000)⟩, ⟨4,10,true,(808671/1000000)⟩, ⟨5,5,false,(217341/250000)⟩, ⟨5,13,true,(724097/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(20587/40000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(217341/250000)), ((7793/62500),(55581/125000)), ((135349/500000),(319793/500000)), ((47833/100000),(220/251)), ((3109/12500),(161721/250000)), ((808671/1000000),1), ((31/251),(455803/1000000)), ((32919/200000),(31657/55000)), ((724097/1000000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(7793/62500)⟩, ⟨7,6,false,(62583/125000)⟩, ⟨7,7,false,(319793/500000)⟩, ⟨8,7,true,(135349/500000)⟩, ⟨9,9,true,(92241/500000)⟩, ⟨10,9,true,(3109/12500)⟩, ⟨11,8,true,(47833/100000)⟩, ⟨12,6,false,(55581/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(20587/40000)), ((31181/250000),(470329/1000000)), ((534321/1000000),(54707/62500)), ((529671/1000000),(869147/1000000)), ((529671/1000000),(54707/62500)), ((529671/1000000),(869147/1000000)), ((7793/62500),(55581/125000)), ((135349/500000),(319793/500000)), ((622671/1000000),(220/251)), ((3109/12500),(161721/250000)), ((808671/1000000),1), ((31/251),(455803/1000000)), ((32919/200000),(31657/55000)), ((724097/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(622671/1000000)⟩, ⟨14,3,false,(217341/250000)⟩, ⟨15,2,false,(54707/62500)⟩, ⟨16,4,false,(54707/62500)⟩, ⟨17,3,false,(869147/1000000)⟩, ⟨18,5,false,(869147/1000000)⟩, ⟨19,1,true,(31181/250000)⟩, ⟨20,2,true,(534321/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61951/500000),(506839/1000000)), ((124791/1000000),(116421/250000)), ((534321/1000000),(54707/62500)), ((21223/40000),(869147/1000000)), ((529671/1000000),(54707/62500)), ((21223/40000),(869147/1000000)), ((7793/62500),(55581/125000)), ((135349/500000),(319793/500000)), ((622671/1000000),(220/251)), ((3109/12500),(161721/250000)), ((808671/1000000),1), ((31/251),(113863/250000)), ((32919/200000),(31657/55000)), ((724097/1000000),1)]
def cutGroup3 : List Cut := [⟨20,5,true,(265279/500000)⟩, ⟨21,1,false,(116421/250000)⟩, ⟨21,3,true,(21223/40000)⟩, ⟨22,5,true,(21223/40000)⟩, ⟨23,0,true,(61951/500000)⟩, ⟨24,1,true,(124791/1000000)⟩, ⟨0,0,false,(506839/1000000)⟩, ⟨2,11,false,(113863/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61951/500000),(506839/1000000)), ((124791/1000000),(116421/250000)), ((534321/1000000),(875207/1000000)), ((21223/40000),(869147/1000000)), ((529671/1000000),(54707/62500)), ((21223/40000),(13567/15625)), ((24987/200000),(55581/125000)), ((135349/500000),(638081/1000000)), ((622671/1000000),(220/251)), ((3109/12500),(161721/250000)), ((811203/1000000),1), ((123913/1000000),(113863/250000)), ((84613/500000),(31657/55000)), ((727577/1000000),1)]
def cutGroup4 : List Cut := [⟨25,11,true,(123913/1000000)⟩, ⟨3,12,true,(84613/500000)⟩, ⟨26,2,false,(875207/1000000)⟩, ⟨4,10,true,(811203/1000000)⟩, ⟨5,5,false,(13567/15625)⟩, ⟨5,13,true,(727577/1000000)⟩, ⟨6,6,true,(24987/200000)⟩, ⟨7,7,false,(638081/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61951/500000),(506839/1000000)), ((124791/1000000),(116421/250000)), ((534321/1000000),(875207/1000000)), ((21223/40000),(13567/15625)), ((529671/1000000),(875207/1000000)), ((21223/40000),(13567/15625)), ((24987/200000),(55351/125000)), ((33887/125000),(638081/1000000)), ((624349/1000000),(875207/1000000)), ((251229/1000000),(638959/1000000)), ((811203/1000000),1), ((123913/1000000),(113863/250000)), ((84613/500000),(31657/55000)), ((727577/1000000),1)]
def cutGroup5 : List Cut := [⟨8,7,true,(33887/125000)⟩, ⟨27,8,false,(875207/1000000)⟩, ⟨10,9,true,(251229/1000000)⟩, ⟨11,9,false,(638959/1000000)⟩, ⟨12,6,false,(55351/125000)⟩, ⟨13,8,true,(624349/1000000)⟩, ⟨14,3,false,(13567/15625)⟩, ⟨28,4,false,(875207/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123931/1000000),(506839/1000000)), ((124947/1000000),(116421/250000)), ((534321/1000000),(43753/50000)), ((21223/40000),(868241/1000000)), ((21223/40000),(43753/50000)), ((21223/40000),(868241/1000000)), ((24987/200000),(55351/125000)), ((33887/125000),(638081/1000000)), ((624349/1000000),(875207/1000000)), ((251229/1000000),(638959/1000000)), ((811203/1000000),1), ((123931/1000000),(113863/250000)), ((84613/500000),(31657/55000)), ((727577/1000000),1)]
def cutGroup6 : List Cut := [⟨29,0,true,(123931/1000000)⟩, ⟨30,11,true,(123931/1000000)⟩, ⟨15,2,false,(43753/50000)⟩, ⟨16,4,false,(43753/50000)⟩, ⟨17,3,false,(868241/1000000)⟩, ⟨18,5,false,(868241/1000000)⟩, ⟨19,1,true,(124947/1000000)⟩, ⟨31,4,true,(21223/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123981/1000000),(505829/1000000)), ((124947/1000000),(465029/1000000)), ((133743/250000),(43753/50000)), ((265403/500000),(868241/1000000)), ((21223/40000),(43753/50000)), ((530803/1000000),(868241/1000000)), ((24987/200000),(55351/125000)), ((33887/125000),(638081/1000000)), ((624349/1000000),(875207/1000000)), ((251229/1000000),(638959/1000000)), ((811203/1000000),1), ((123981/1000000),(454817/1000000)), ((84613/500000),(31657/55000)), ((727577/1000000),1)]
def cutGroup7 : List Cut := [⟨20,2,true,(133743/250000)⟩, ⟨20,5,true,(530803/1000000)⟩, ⟨21,1,false,(465029/1000000)⟩, ⟨21,3,true,(265403/500000)⟩, ⟨23,0,true,(123981/1000000)⟩, ⟨0,0,false,(505829/1000000)⟩, ⟨2,11,false,(454817/1000000)⟩, ⟨25,11,true,(123981/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123981/1000000),(505829/1000000)), ((124947/1000000),(465029/1000000)), ((133743/250000),(218761/250000)), ((265403/500000),(868241/1000000)), ((21223/40000),(43753/50000)), ((530803/1000000),(86811/100000)), ((62489/500000),(55351/125000)), ((135587/500000),(318921/500000)), ((624349/1000000),(875207/1000000)), ((251229/1000000),(638959/1000000)), ((202993/250000),1), ((123981/1000000),(454817/1000000)), ((42483/250000),(31657/55000)), ((182049/250000),1)]
def cutGroup8 : List Cut := [⟨3,12,true,(42483/250000)⟩, ⟨26,2,false,(218761/250000)⟩, ⟨4,10,true,(202993/250000)⟩, ⟨5,5,false,(86811/100000)⟩, ⟨5,13,true,(182049/250000)⟩, ⟨6,6,true,(62489/500000)⟩, ⟨7,7,false,(318921/500000)⟩, ⟨8,7,true,(135587/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((123981/1000000),(505829/1000000)), ((124947/1000000),(465029/1000000)), ((133743/250000),(437511/500000)), ((265403/500000),(86811/100000)), ((21223/40000),(218761/250000)), ((530803/1000000),(86811/100000)), ((62489/500000),(88509/200000)), ((135587/500000),(318921/500000)), ((312583/500000),(218761/250000)), ((251699/1000000),(637979/1000000)), ((202993/250000),1), ((123981/1000000),(454817/1000000)), ((42483/250000),(31657/55000)), ((182049/250000),1)]
def cutGroup9 : List Cut := [⟨27,8,false,(218761/250000)⟩, ⟨10,9,true,(251699/1000000)⟩, ⟨11,9,false,(637979/1000000)⟩, ⟨12,6,false,(88509/200000)⟩, ⟨13,8,true,(312583/500000)⟩, ⟨14,3,false,(86811/100000)⟩, ⟨28,4,false,(218761/250000)⟩, ⟨15,2,false,(437511/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨16,4,false,(437511/500000)⟩, ⟨19,1,true,(62489/500000)⟩, ⟨31,4,true,(265403/500000)⟩, ⟨20,2,true,(66883/125000)⟩, ⟨20,5,true,(530837/1000000)⟩, ⟨21,1,false,(58117/125000)⟩, ⟨21,3,true,(530837/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  exact coordinate_bounds p hbox hs hstate27


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-46928875877/500000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-48948868099/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-346242328571/5500000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((19199936271/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-101039969387/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-41860040717/1000000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-63372562883/1375000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-22450767191/250000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((67919231097/2750000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((16068488613/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-149944912991/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨149, false, (469163/1000000)⟩, ⟨458, false, (186969937473/500000000000)⟩, ⟨145, false, (469163/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86811/100000)⟩, ⟨345, false, (23431620619/50000000000)⟩, ⟨129, false, (38567975959/68750000000)⟩, ⟨258, false, (206176759683/250000000000)⟩, ⟨125, false, (41046787873/50000000000)⟩, ⟨248, false, (325564622919/500000000000)⟩, ⟨123, false, (16278017421/25000000000)⟩, ⟨234, false, (16278017421/25000000000)⟩, ⟨58, false, (876019/1000000)⟩, ⟨48, false, (744129/1000000)⟩, ⟨14, false, (744129/1000000)⟩, ⟨45, false, (41253587129/62500000000)⟩, ⟨13, false, (325564622919/500000000000)⟩, ⟨35, false, (437511/500000)⟩, ⟨34, false, (411416422591/500000000000)⟩, ⟨29, false, (358121406201/687500000000)⟩, ⟨25, false, (336184695647/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (163234695619/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (51150587027/500000000000)⟩, ⟨145, true, (13189/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (26568379381/50000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (530837/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (85101629509/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (530837/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (266455090059/500000000000)⟩, ⟨34, true, (333666991/976562500)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10926815573/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (469163/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((469163/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (186969937473/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((186969937473/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (469163/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((469163/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (86811/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((86811/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (23431620619/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((23431620619/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (38567975959/68750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((38567975959/68750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (206176759683/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((206176759683/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (41046787873/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((41046787873/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (325564622919/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((325564622919/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (16278017421/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((16278017421/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (16278017421/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((16278017421/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (876019/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((876019/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (744129/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((744129/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (744129/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((744129/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41253587129/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41253587129/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (325564622919/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((325564622919/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437511/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437511/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (411416422591/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((411416422591/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (358121406201/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((358121406201/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (336184695647/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((336184695647/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (163234695619/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-163234695619/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (51150587027/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-51150587027/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (13189/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13189/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26568379381/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26568379381/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (530837/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-530837/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85101629509/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85101629509/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (530837/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-530837/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (266455090059/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-266455090059/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (333666991/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-333666991/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10926815573/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10926815573/62500000000))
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (1,[258, 47]), (-1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (5,4,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.2
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 5 4 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [57, 55, 30], ⟨45, true, (288301/1000000)⟩⟩, ⟨.polynomial 1, [13, 56, 52], ⟨568, false, (690019/1000000)⟩⟩, ⟨.polynomial 2, [66, 56, 64, 60, 19], ⟨28, true, (103413/1000000)⟩⟩, ⟨.polynomial 3, [63, 58, 62, 60, 18], ⟨36, true, (61613/500000)⟩⟩, ⟨.polynomial 4, [61, 58, 60, 59, 19], ⟨68, true, (34273/250000)⟩⟩, ⟨.polynomial 5, [65, 40, 64, 42, 10], ⟨37, true, (173561/1000000)⟩⟩, ⟨.polynomial 6, [55, 42, 54, 45, 10], ⟨235, true, (130221/500000)⟩⟩, ⟨.polynomial 7, [56, 42, 0, 44, 12], ⟨237, true, (26763/250000)⟩⟩]
def state0 : List Endpoint := [⟨237, true, (26763/250000)⟩, ⟨235, true, (130221/500000)⟩, ⟨37, true, (173561/1000000)⟩, ⟨68, true, (34273/250000)⟩, ⟨36, true, (61613/500000)⟩, ⟨28, true, (103413/1000000)⟩, ⟨568, false, (690019/1000000)⟩, ⟨45, true, (288301/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 43, 45, 44, 13], ⟨137, true, (105397/500000)⟩⟩, ⟨.polynomial 9, [58, 40, 55, 48, 13], ⟨245, true, (3328/15625)⟩⟩, ⟨.polynomial 10, [56, 47, 55, 48, 21], ⟨147, true, (151639/1000000)⟩⟩, ⟨.polynomial 11, [1, 34, 55, 38, 13], ⟨259, true, (109697/1000000)⟩⟩, ⟨.polynomial 12, [51, 35, 48, 39, 14], ⟨359, true, (32127/200000)⟩⟩, ⟨.polynomial 13, [10, 47, 67, 60, 20], ⟨38, true, (22649/200000)⟩⟩, ⟨.polynomial 14, [68, 35, 9, 36, 12], ⟨78, true, (112013/1000000)⟩⟩, ⟨.polynomial 15, [63, 72, 48, 78, 58, 75, 29], ⟨236, true, (4971/50000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (4971/50000)⟩, ⟨78, true, (112013/1000000)⟩, ⟨38, true, (22649/200000)⟩, ⟨359, true, (32127/200000)⟩, ⟨259, true, (109697/1000000)⟩, ⟨147, true, (151639/1000000)⟩, ⟨245, true, (3328/15625)⟩, ⟨137, true, (105397/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 57, 39, 0, 3, 59, 19], ⟨256, true, (10667/100000)⟩⟩, ⟨.polynomial 17, [16, 50, 72, 55, 74, 53, 33], ⟨456, true, (192891/1000000)⟩⟩, ⟨.polynomial 18, [80, 44, 72, 63, 15, 47, 25], ⟨47, true, (15173/125000)⟩⟩, ⟨.polynomial 19, [80, 74, 2], ⟨25, true, (29267/100000)⟩⟩, ⟨.polynomial 20, [14, 1, 57], ⟨34, true, (77589/200000)⟩⟩, ⟨.polynomial 21, [78, 76, 3], ⟨45, true, (378891/1000000)⟩⟩, ⟨.polynomial 22, [3, 7, 48], ⟨48, true, (326397/1000000)⟩⟩, ⟨.polynomial 23, [15, 68, 60], ⟨234, true, (73263/250000)⟩⟩]
def state2 : List Endpoint := [⟨234, true, (73263/250000)⟩, ⟨48, true, (326397/1000000)⟩, ⟨45, true, (378891/1000000)⟩, ⟨34, true, (77589/200000)⟩, ⟨25, true, (29267/100000)⟩, ⟨47, true, (15173/125000)⟩, ⟨456, true, (192891/1000000)⟩, ⟨256, true, (10667/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [0], ⟨123, true, (73263/250000)⟩⟩, ⟨.polynomial 25, [64], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [46, 9, 81, 87, 78, 68, 49], ⟨169, true, (59363/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [43, 60, 80, 23, 81, 61, 51], ⟨568, true, (347257/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [43, 10, 83, 85, 5, 82], ⟨68, true, (14377/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [44, 11, 84, 86, 93, 5, 22], ⟨236, true, (72389/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [45, 12, 85, 87, 48, 35], ⟨346, false, (656993/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [46, 13, 86, 88, 44, 32], ⟨468, false, (293563/500000)⟩⟩]
def state3 : List Endpoint := [⟨468, false, (293563/500000)⟩, ⟨346, false, (656993/1000000)⟩, ⟨236, true, (72389/500000)⟩, ⟨68, true, (14377/100000)⟩, ⟨568, true, (347257/1000000)⟩, ⟨169, true, (59363/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (73263/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [47, 14, 87, 89, 44, 60], ⟨568, false, (616059/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [46, 59, 18, 14, 97, 9, 80], ⟨237, true, (123113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [44, 67, 77, 4, 22, 21, 57], ⟨569, true, (21009/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [44, 61, 75, 80, 15, 13, 89], ⟨57, true, (181153/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [45, 62, 76, 81, 97, 93, 7], ⟨67, true, (100251/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [46, 63, 77, 82, 20, 19, 9], ⟨567, true, (153347/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [44, 11, 79, 81, 4, 29, 70], ⟨367, true, (1189/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [45, 12, 80, 82, 84, 28, 64], ⟨467, true, (102721/1000000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (102721/1000000)⟩, ⟨367, true, (1189/10000)⟩, ⟨567, true, (153347/1000000)⟩, ⟨67, true, (100251/1000000)⟩, ⟨57, true, (181153/500000)⟩, ⟨569, true, (21009/200000)⟩, ⟨237, true, (123113/1000000)⟩, ⟨568, false, (616059/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨467, true, (102721/1000000)⟩, ⟨367, true, (1189/10000)⟩, ⟨567, true, (153347/1000000)⟩, ⟨67, true, (100251/1000000)⟩, ⟨57, true, (181153/500000)⟩, ⟨569, true, (21009/200000)⟩, ⟨568, false, (616059/1000000)⟩, ⟨468, false, (293563/500000)⟩, ⟨346, false, (656993/1000000)⟩, ⟨236, true, (72389/500000)⟩, ⟨68, true, (14377/100000)⟩, ⟨169, true, (59363/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (73263/250000)⟩, ⟨234, true, (73263/250000)⟩, ⟨45, true, (378891/1000000)⟩, ⟨34, true, (77589/200000)⟩, ⟨25, true, (29267/100000)⟩, ⟨47, true, (15173/125000)⟩, ⟨38, true, (22649/200000)⟩, ⟨359, true, (32127/200000)⟩, ⟨149, false, (469163/1000000)⟩, ⟨145, false, (469163/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86811/100000)⟩, ⟨345, false, (23431620619/50000000000)⟩, ⟨258, false, (206176759683/250000000000)⟩, ⟨125, false, (41046787873/50000000000)⟩, ⟨248, false, (325564622919/500000000000)⟩, ⟨234, false, (16278017421/25000000000)⟩, ⟨45, false, (41253587129/62500000000)⟩, ⟨13, false, (325564622919/500000000000)⟩, ⟨35, false, (437511/500000)⟩, ⟨29, false, (358121406201/687500000000)⟩, ⟨25, false, (336184695647/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13189/100000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (26568379381/50000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (530837/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (85101629509/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (530837/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (266455090059/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 26, 27, 40, 42, 43, 44, 45, 47, 48, 49, 51, 55, 56, 57, 59, 60, 61, 62, 63, 66, 67, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 90, 92, 93, 94, 95, 97, 99, 101, 104] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [25, 40, 44, 46, 16, 62], ⟨37, true, (182743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [26, 41, 45, 47, 14, 55, 53], ⟨127, true, (349637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [10, 2, 3, 48, 22, 41, 7], ⟨579, true, (105279/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [10, 38, 41, 3, 17, 12, 58], ⟨237, true, (132889/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [10, 39, 40, 6, 63, 14], ⟨78, true, (126469/1000000)⟩⟩, ⟨.polynomial 26, [20, 39], ⟨245, true, (48231/200000)⟩⟩, ⟨.polynomial 27, [9, 41], ⟨58, true, (700101/1000000)⟩⟩, ⟨.polynomial 28, [6, 25, 53], ⟨34, true, (397127/1000000)⟩⟩]
def state5 : List Endpoint := [⟨34, true, (397127/1000000)⟩, ⟨58, true, (700101/1000000)⟩, ⟨245, true, (48231/200000)⟩, ⟨78, true, (126469/1000000)⟩, ⟨237, true, (132889/1000000)⟩, ⟨579, true, (105279/1000000)⟩, ⟨127, true, (349637/1000000)⟩, ⟨37, true, (182743/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [26, 3, 46], ⟨48, true, (340853/1000000)⟩⟩, ⟨.polynomial 30, [5, 62, 55], ⟨234, true, (318889/1000000)⟩⟩, ⟨.polynomial 31, [19, 61, 52], ⟨123, true, (165389/500000)⟩⟩, ⟨.polynomial 32, [62, 61, 22], ⟨129, true, (152363/500000)⟩⟩, ⟨.polynomial 2, [76, 5, 29, 31, 44], ⟨28, true, (56143/500000)⟩⟩, ⟨.polynomial 4, [74, 6, 4, 73, 43], ⟨68, true, (146667/1000000)⟩⟩, ⟨.polynomial 5, [6, 58, 76, 60, 39], ⟨37, true, (36913/200000)⟩⟩, ⟨.polynomial 6, [5, 60, 4, 63, 39], ⟨235, true, (301499/1000000)⟩⟩]
def state6 : List Endpoint := [⟨235, true, (301499/1000000)⟩, ⟨37, true, (36913/200000)⟩, ⟨68, true, (146667/1000000)⟩, ⟨28, true, (56143/500000)⟩, ⟨129, true, (152363/500000)⟩, ⟨123, true, (165389/500000)⟩, ⟨234, true, (318889/1000000)⟩, ⟨48, true, (340853/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 11, [10, 53, 68, 55, 38], ⟨259, true, (1441/12500)⟩⟩, ⟨.polynomial 33, [6, 54, 5, 62, 44], ⟨139, true, (29339/125000)⟩⟩, ⟨.polynomial 34, [65, 55, 0, 59, 30], ⟨149, true, (55703/500000)⟩⟩, ⟨.polynomial 13, [6, 62, 12, 74, 45], ⟨38, true, (23387/200000)⟩⟩, ⟨.polynomial 14, [13, 55, 6, 56, 26], ⟨78, true, (127827/1000000)⟩⟩, ⟨.polynomial 16, [66, 71, 58, 30, 41, 72, 44], ⟨256, true, (112783/1000000)⟩⟩, ⟨.polynomial 35, [70, 20, 63, 18, 67, 75, 46], ⟨257, true, (189483/1000000)⟩⟩, ⟨.polynomial 36, [77, 43, 4, 7, 11, 71, 35], ⟨249, true, (282771/1000000)⟩⟩]
def state7 : List Endpoint := [⟨249, true, (282771/1000000)⟩, ⟨257, true, (189483/1000000)⟩, ⟨256, true, (112783/1000000)⟩, ⟨78, true, (127827/1000000)⟩, ⟨38, true, (23387/200000)⟩, ⟨149, true, (55703/500000)⟩, ⟨139, true, (29339/125000)⟩, ⟨259, true, (1441/12500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 17, [39, 66, 84, 71, 85, 69, 55], ⟨456, true, (205829/1000000)⟩⟩, ⟨.polynomial 18, [42, 63, 18, 78, 12, 65, 51], ⟨47, true, (62307/500000)⟩⟩, ⟨.polynomial 19, [89, 86, 4], ⟨25, true, (298783/1000000)⟩⟩, ⟨.polynomial 20, [12, 1, 73], ⟨34, true, (402179/1000000)⟩⟩, ⟨.polynomial 21, [89, 88, 3], ⟨45, true, (391829/1000000)⟩⟩, ⟨.polynomial 22, [3, 8, 67], ⟨48, true, (345441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 8, 90, 93, 87, 18, 67], ⟨169, true, (24457/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 81, 87, 94, 35, 8, 28], ⟨567, true, (831/5000)⟩⟩]
def state8 : List Endpoint := [⟨567, true, (831/5000)⟩, ⟨169, true, (24457/200000)⟩, ⟨48, true, (345441/1000000)⟩, ⟨45, true, (391829/1000000)⟩, ⟨34, true, (402179/1000000)⟩, ⟨25, true, (298783/1000000)⟩, ⟨47, true, (62307/500000)⟩, ⟨456, true, (205829/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨567, true, (831/5000)⟩, ⟨169, true, (24457/200000)⟩, ⟨48, true, (345441/1000000)⟩, ⟨45, true, (391829/1000000)⟩, ⟨34, true, (402179/1000000)⟩, ⟨25, true, (298783/1000000)⟩, ⟨47, true, (62307/500000)⟩, ⟨456, true, (205829/1000000)⟩, ⟨249, true, (282771/1000000)⟩, ⟨38, true, (23387/200000)⟩, ⟨259, true, (1441/12500)⟩, ⟨235, true, (301499/1000000)⟩, ⟨123, true, (165389/500000)⟩, ⟨234, true, (318889/1000000)⟩, ⟨58, true, (700101/1000000)⟩, ⟨237, true, (132889/1000000)⟩, ⟨467, true, (102721/1000000)⟩, ⟨568, false, (616059/1000000)⟩, ⟨468, false, (293563/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨359, true, (32127/200000)⟩, ⟨149, false, (469163/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86811/100000)⟩, ⟨345, false, (23431620619/50000000000)⟩, ⟨258, false, (206176759683/250000000000)⟩, ⟨125, false, (41046787873/50000000000)⟩, ⟨248, false, (325564622919/500000000000)⟩, ⟨234, false, (16278017421/25000000000)⟩, ⟨45, false, (41253587129/62500000000)⟩, ⟨13, false, (325564622919/500000000000)⟩, ⟨35, false, (437511/500000)⟩, ⟨29, false, (358121406201/687500000000)⟩, ⟨25, false, (336184695647/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13189/100000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (26568379381/50000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (530837/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (85101629509/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (530837/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (266455090059/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 15, 16, 21, 22, 25, 28, 32, 38, 39, 44, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [29, 7, 58, 59, 2, 14], ⟨68, true, (147313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [30, 8, 59, 60, 63, 14, 12], ⟨236, true, (154203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [30, 47, 54, 17, 12, 22, 40], ⟨579, true, (52921/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [30, 40, 51, 55, 8, 6, 17], ⟨57, true, (23087/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [31, 41, 52, 56, 65, 63, 3], ⟨67, true, (100757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [29, 44, 48, 50, 9, 65], ⟨37, true, (5799/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [30, 45, 49, 51, 18, 59, 57], ⟨127, true, (37239/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [25, 41, 44, 23, 20, 5, 61], ⟨237, true, (5539/40000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (5539/40000)⟩, ⟨127, true, (37239/100000)⟩, ⟨37, true, (5799/31250)⟩, ⟨67, true, (100757/1000000)⟩, ⟨57, true, (23087/62500)⟩, ⟨579, true, (52921/500000)⟩, ⟨236, true, (154203/1000000)⟩, ⟨68, true, (147313/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [25, 42, 43, 8, 22, 7], ⟨78, true, (5117/40000)⟩⟩, ⟨.polynomial 27, [4, 43], ⟨58, true, (700607/1000000)⟩⟩, ⟨.polynomial 28, [4, 16, 55], ⟨34, true, (201591/500000)⟩⟩, ⟨.polynomial 29, [17, 2, 48], ⟨48, true, (345539/1000000)⟩⟩, ⟨.polynomial 30, [4, 64, 57], ⟨234, true, (12979/40000)⟩⟩, ⟨.polynomial 31, [11, 63, 54], ⟨123, true, (340203/1000000)⟩⟩, ⟨.polynomial 32, [64, 63, 15], ⟨129, true, (61657/200000)⟩⟩, ⟨.polynomial 2, [77, 5, 20, 24, 46], ⟨28, true, (11439/100000)⟩⟩]
def state10 : List Endpoint := [⟨28, true, (11439/100000)⟩, ⟨129, true, (61657/200000)⟩, ⟨123, true, (340203/1000000)⟩, ⟨234, true, (12979/40000)⟩, ⟨48, true, (345539/1000000)⟩, ⟨34, true, (201591/500000)⟩, ⟨58, true, (700607/1000000)⟩, ⟨78, true, (5117/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [75, 6, 4, 74, 45], ⟨68, true, (73699/500000)⟩⟩, ⟨.polynomial 5, [6, 60, 77, 62, 41], ⟨37, true, (185767/1000000)⟩⟩, ⟨.polynomial 6, [5, 62, 4, 65, 41], ⟨235, true, (307947/1000000)⟩⟩, ⟨.polynomial 33, [5, 55, 4, 63, 45], ⟨139, true, (238083/1000000)⟩⟩, ⟨.polynomial 34, [66, 56, 0, 60, 39], ⟨149, true, (112023/1000000)⟩⟩, ⟨.polynomial 13, [5, 63, 11, 75, 46], ⟨38, true, (117703/1000000)⟩⟩, ⟨.polynomial 14, [12, 56, 5, 57, 39], ⟨78, true, (64007/500000)⟩⟩, ⟨.polynomial 37, [31, 59, 8, 61, 44], ⟨259, true, (58581/500000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (58581/500000)⟩, ⟨78, true, (64007/500000)⟩, ⟨38, true, (117703/1000000)⟩, ⟨149, true, (112023/1000000)⟩, ⟨139, true, (238083/1000000)⟩, ⟨235, true, (307947/1000000)⟩, ⟨37, true, (185767/1000000)⟩, ⟨68, true, (73699/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [68, 73, 60, 22, 44, 74, 46], ⟨256, true, (114053/1000000)⟩⟩, ⟨.polynomial 35, [72, 18, 65, 17, 69, 77, 48], ⟨257, true, (49411/250000)⟩⟩, ⟨.polynomial 36, [79, 46, 5, 7, 11, 73, 45], ⟨249, true, (8919/31250)⟩⟩, ⟨.polynomial 17, [30, 68, 85, 73, 86, 71, 57], ⟨456, true, (207677/1000000)⟩⟩, ⟨.polynomial 18, [33, 65, 18, 80, 12, 67, 53], ⟨47, true, (125597/1000000)⟩⟩, ⟨.polynomial 19, [90, 87, 4], ⟨25, true, (300053/1000000)⟩⟩, ⟨.polynomial 20, [12, 1, 75], ⟨34, true, (101091/250000)⟩⟩, ⟨.polynomial 21, [90, 89, 3], ⟨45, true, (393677/1000000)⟩⟩]
def state12 : List Endpoint := [⟨45, true, (393677/1000000)⟩, ⟨34, true, (101091/250000)⟩, ⟨25, true, (300053/1000000)⟩, ⟨47, true, (125597/1000000)⟩, ⟨456, true, (207677/1000000)⟩, ⟨249, true, (8919/31250)⟩, ⟨257, true, (49411/250000)⟩, ⟨256, true, (114053/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [3, 9, 69], ⟨48, true, (346611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 8, 91, 94, 89, 18, 69], ⟨169, true, (122777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 83, 89, 95, 30, 8, 31], ⟨567, true, (33857/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [64, 7, 93, 94, 2, 25], ⟨68, true, (147549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [65, 8, 94, 95, 98, 23, 17], ⟨236, true, (155899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [65, 82, 89, 29, 13, 57, 75], ⟨579, true, (106111/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [65, 75, 86, 90, 8, 6, 28], ⟨57, true, (74127/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [66, 76, 87, 91, 100, 98, 3], ⟨67, true, (100791/1000000)⟩⟩]
def state13 : List Endpoint := [⟨67, true, (100791/1000000)⟩, ⟨57, true, (74127/200000)⟩, ⟨579, true, (106111/1000000)⟩, ⟨236, true, (155899/1000000)⟩, ⟨68, true, (147549/1000000)⟩, ⟨567, true, (33857/200000)⟩, ⟨169, true, (122777/1000000)⟩, ⟨48, true, (346611/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨67, true, (100791/1000000)⟩, ⟨57, true, (74127/200000)⟩, ⟨579, true, (106111/1000000)⟩, ⟨236, true, (155899/1000000)⟩, ⟨68, true, (147549/1000000)⟩, ⟨567, true, (33857/200000)⟩, ⟨169, true, (122777/1000000)⟩, ⟨45, true, (393677/1000000)⟩, ⟨34, true, (101091/250000)⟩, ⟨25, true, (300053/1000000)⟩, ⟨47, true, (125597/1000000)⟩, ⟨249, true, (8919/31250)⟩, ⟨38, true, (117703/1000000)⟩, ⟨123, true, (340203/1000000)⟩, ⟨234, true, (12979/40000)⟩, ⟨58, true, (700607/1000000)⟩, ⟨467, true, (102721/1000000)⟩, ⟨568, false, (616059/1000000)⟩, ⟨468, false, (293563/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨359, true, (32127/200000)⟩, ⟨149, false, (469163/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86811/100000)⟩, ⟨345, false, (23431620619/50000000000)⟩, ⟨258, false, (206176759683/250000000000)⟩, ⟨125, false, (41046787873/50000000000)⟩, ⟨248, false, (325564622919/500000000000)⟩, ⟨234, false, (16278017421/25000000000)⟩, ⟨45, false, (41253587129/62500000000)⟩, ⟨13, false, (325564622919/500000000000)⟩, ⟨35, false, (437511/500000)⟩, ⟨29, false, (358121406201/687500000000)⟩, ⟨25, false, (336184695647/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13189/100000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (26568379381/50000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (530837/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (85101629509/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (530837/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (266455090059/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 18, 26, 27, 30, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [24, 39, 43, 45, 8, 60], ⟨37, true, (186001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [25, 40, 44, 46, 14, 54, 52], ⟨127, true, (189037/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [20, 36, 39, 18, 16, 5, 56], ⟨237, true, (34907/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [20, 37, 38, 8, 18, 7], ⟨78, true, (128037/1000000)⟩⟩, ⟨.polynomial 27, [4, 38], ⟨58, true, (700641/1000000)⟩⟩, ⟨.polynomial 28, [4, 15, 50], ⟨34, true, (202299/500000)⟩⟩, ⟨.polynomial 29, [16, 2, 43], ⟨48, true, (173317/500000)⟩⟩, ⟨.polynomial 30, [4, 59, 52], ⟨234, true, (81407/250000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (81407/250000)⟩, ⟨48, true, (173317/500000)⟩, ⟨34, true, (202299/500000)⟩, ⟨58, true, (700641/1000000)⟩, ⟨78, true, (128037/1000000)⟩, ⟨237, true, (34907/250000)⟩, ⟨127, true, (189037/500000)⟩, ⟨37, true, (186001/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [11, 58, 49], ⟨123, true, (341899/1000000)⟩⟩, ⟨.polynomial 32, [59, 58, 15], ⟨129, true, (308777/1000000)⟩⟩, ⟨.polynomial 2, [72, 5, 19, 22, 41], ⟨28, true, (114827/1000000)⟩⟩, ⟨.polynomial 4, [70, 6, 4, 69, 40], ⟨68, true, (147557/1000000)⟩⟩, ⟨.polynomial 5, [6, 55, 72, 57, 36], ⟨37, true, (2907/15625)⟩⟩, ⟨.polynomial 6, [5, 57, 4, 60, 36], ⟨235, true, (154599/500000)⟩⟩, ⟨.polynomial 33, [5, 50, 4, 58, 40], ⟨139, true, (119297/500000)⟩⟩, ⟨.polynomial 34, [61, 51, 0, 55, 34], ⟨149, true, (28029/250000)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (28029/250000)⟩, ⟨139, true, (119297/500000)⟩, ⟨235, true, (154599/500000)⟩, ⟨37, true, (2907/15625)⟩, ⟨68, true, (147557/1000000)⟩, ⟨28, true, (114827/1000000)⟩, ⟨129, true, (308777/1000000)⟩, ⟨123, true, (341899/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [5, 58, 11, 70, 41], ⟨38, true, (23571/200000)⟩⟩, ⟨.polynomial 14, [12, 51, 5, 52, 34], ⟨78, true, (128043/1000000)⟩⟩, ⟨.polynomial 37, [29, 54, 8, 56, 39], ⟨259, true, (58891/500000)⟩⟩, ⟨.polynomial 16, [63, 68, 55, 22, 39, 69, 41], ⟨256, true, (57141/500000)⟩⟩, ⟨.polynomial 35, [67, 18, 60, 17, 64, 72, 43], ⟨257, true, (99823/500000)⟩⟩, ⟨.polynomial 36, [74, 41, 5, 7, 11, 68, 40], ⟨249, true, (285833/1000000)⟩⟩, ⟨.polynomial 17, [29, 63, 80, 68, 81, 66, 52], ⟨456, true, (207941/1000000)⟩⟩, ⟨.polynomial 18, [32, 60, 18, 75, 12, 62, 48], ⟨47, true, (62897/500000)⟩⟩]
def state16 : List Endpoint := [⟨47, true, (62897/500000)⟩, ⟨456, true, (207941/1000000)⟩, ⟨249, true, (285833/1000000)⟩, ⟨257, true, (99823/500000)⟩, ⟨256, true, (57141/500000)⟩, ⟨259, true, (58891/500000)⟩, ⟨78, true, (128043/1000000)⟩, ⟨38, true, (23571/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 19, [85, 82, 4], ⟨25, true, (150141/500000)⟩⟩, ⟨.polynomial 20, [12, 1, 70], ⟨34, true, (202421/500000)⟩⟩, ⟨.polynomial 21, [85, 84, 3], ⟨45, true, (393941/1000000)⟩⟩, ⟨.polynomial 22, [3, 9, 64], ⟨48, true, (346837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [61, 8, 86, 89, 84, 18, 64], ⟨169, true, (24569/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [61, 78, 84, 90, 30, 8, 31], ⟨567, true, (170037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [59, 7, 88, 89, 2, 25], ⟨68, true, (73793/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [60, 8, 89, 90, 93, 23, 17], ⟨236, true, (78119/500000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (78119/500000)⟩, ⟨68, true, (73793/500000)⟩, ⟨567, true, (170037/1000000)⟩, ⟨169, true, (24569/200000)⟩, ⟨48, true, (346837/1000000)⟩, ⟨45, true, (393941/1000000)⟩, ⟨34, true, (202421/500000)⟩, ⟨25, true, (150141/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨236, true, (78119/500000)⟩, ⟨68, true, (73793/500000)⟩, ⟨567, true, (170037/1000000)⟩, ⟨169, true, (24569/200000)⟩, ⟨45, true, (393941/1000000)⟩, ⟨34, true, (202421/500000)⟩, ⟨25, true, (150141/500000)⟩, ⟨47, true, (62897/500000)⟩, ⟨249, true, (285833/1000000)⟩, ⟨259, true, (58891/500000)⟩, ⟨38, true, (23571/200000)⟩, ⟨123, true, (341899/1000000)⟩, ⟨234, true, (81407/250000)⟩, ⟨58, true, (700641/1000000)⟩, ⟨237, true, (34907/250000)⟩, ⟨467, true, (102721/1000000)⟩, ⟨568, false, (616059/1000000)⟩, ⟨468, false, (293563/500000)⟩, ⟨359, true, (32127/200000)⟩, ⟨149, false, (469163/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86811/100000)⟩, ⟨345, false, (23431620619/50000000000)⟩, ⟨258, false, (206176759683/250000000000)⟩, ⟨248, false, (325564622919/500000000000)⟩, ⟨234, false, (16278017421/25000000000)⟩, ⟨45, false, (41253587129/62500000000)⟩, ⟨13, false, (325564622919/500000000000)⟩, ⟨35, false, (437511/500000)⟩, ⟨29, false, (358121406201/687500000000)⟩, ⟨25, false, (336184695647/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13189/100000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (26568379381/50000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (530837/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (85101629509/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (530837/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (266455090059/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 10, 13, 15, 23, 24, 27, 29, 48, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [25, 42, 49, 14, 9, 18, 35], ⟨579, true, (106199/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [25, 35, 46, 50, 7, 5, 14], ⟨57, true, (370841/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [26, 36, 47, 51, 60, 58, 3], ⟨67, true, (25199/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [25, 39, 43, 45, 8, 60], ⟨37, true, (11631/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [26, 40, 44, 46, 15, 54, 52], ⟨127, true, (378493/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [22, 36, 39, 20, 17, 5, 56], ⟨237, true, (17483/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [22, 37, 38, 8, 19, 7], ⟨78, true, (128047/1000000)⟩⟩, ⟨.polynomial 27, [4, 38], ⟨58, true, (350323/500000)⟩⟩]
def state18 : List Endpoint := [⟨58, true, (350323/500000)⟩, ⟨78, true, (128047/1000000)⟩, ⟨237, true, (17483/125000)⟩, ⟨127, true, (378493/1000000)⟩, ⟨37, true, (11631/62500)⟩, ⟨67, true, (25199/250000)⟩, ⟨57, true, (370841/1000000)⟩, ⟨579, true, (106199/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [4, 15, 50], ⟨34, true, (40489/100000)⟩⟩, ⟨.polynomial 29, [16, 2, 43], ⟨48, true, (346841/1000000)⟩⟩, ⟨.polynomial 30, [4, 59, 52], ⟨234, true, (40733/125000)⟩⟩, ⟨.polynomial 31, [11, 58, 49], ⟨123, true, (171119/500000)⟩⟩, ⟨.polynomial 32, [59, 58, 15], ⟨129, true, (61769/200000)⟩⟩, ⟨.polynomial 2, [72, 5, 19, 23, 41], ⟨28, true, (114911/1000000)⟩⟩, ⟨.polynomial 4, [70, 6, 4, 69, 40], ⟨68, true, (147587/1000000)⟩⟩, ⟨.polynomial 5, [6, 55, 72, 57, 37], ⟨37, true, (93053/500000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (93053/500000)⟩, ⟨68, true, (147587/1000000)⟩, ⟨28, true, (114911/1000000)⟩, ⟨129, true, (61769/200000)⟩, ⟨123, true, (171119/500000)⟩, ⟨234, true, (40733/125000)⟩, ⟨48, true, (346841/1000000)⟩, ⟨34, true, (40489/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [5, 57, 4, 60, 37], ⟨235, true, (309451/1000000)⟩⟩, ⟨.polynomial 13, [3, 56, 9, 68, 40], ⟨38, true, (29471/250000)⟩⟩, ⟨.polynomial 14, [10, 49, 3, 50, 34], ⟨78, true, (8003/62500)⟩⟩, ⟨.polynomial 37, [27, 52, 6, 54, 38], ⟨259, true, (2947/25000)⟩⟩, ⟨.polynomial 16, [61, 66, 53, 20, 38, 67, 40], ⟨256, true, (14291/125000)⟩⟩, ⟨.polynomial 35, [65, 16, 58, 15, 62, 70, 42], ⟨257, true, (199817/1000000)⟩⟩, ⟨.polynomial 17, [26, 60, 77, 65, 78, 63, 49], ⟨456, true, (207979/1000000)⟩⟩, ⟨.polynomial 18, [29, 57, 15, 72, 9, 59, 46], ⟨47, true, (12583/100000)⟩⟩]
def state20 : List Endpoint := [⟨47, true, (12583/100000)⟩, ⟨456, true, (207979/1000000)⟩, ⟨257, true, (199817/1000000)⟩, ⟨256, true, (14291/125000)⟩, ⟨259, true, (2947/25000)⟩, ⟨78, true, (8003/62500)⟩, ⟨38, true, (29471/250000)⟩, ⟨235, true, (309451/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 19, [82, 79, 3], ⟨25, true, (37541/125000)⟩⟩, ⟨.polynomial 20, [9, 1, 67], ⟨34, true, (50617/125000)⟩⟩, ⟨.polynomial 21, [82, 81, 3], ⟨45, true, (393979/1000000)⟩⟩, ⟨.polynomial 22, [3, 8, 61], ⟨48, true, (173439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 7, 83, 86, 81, 15, 61], ⟨169, true, (61427/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [58, 75, 81, 87, 27, 7, 28], ⟨567, true, (170161/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [56, 7, 85, 86, 2, 22], ⟨68, true, (18449/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [57, 8, 86, 87, 90, 20, 14], ⟨236, true, (156307/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (156307/1000000)⟩, ⟨68, true, (18449/125000)⟩, ⟨567, true, (170161/1000000)⟩, ⟨169, true, (61427/500000)⟩, ⟨48, true, (173439/500000)⟩, ⟨45, true, (393979/1000000)⟩, ⟨34, true, (50617/125000)⟩, ⟨25, true, (37541/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨236, true, (156307/1000000)⟩, ⟨68, true, (18449/125000)⟩, ⟨567, true, (170161/1000000)⟩, ⟨169, true, (61427/500000)⟩, ⟨45, true, (393979/1000000)⟩, ⟨34, true, (50617/125000)⟩, ⟨25, true, (37541/125000)⟩, ⟨47, true, (12583/100000)⟩, ⟨259, true, (2947/25000)⟩, ⟨38, true, (29471/250000)⟩, ⟨123, true, (171119/500000)⟩, ⟨234, true, (40733/125000)⟩, ⟨58, true, (350323/500000)⟩, ⟨237, true, (17483/125000)⟩, ⟨467, true, (102721/1000000)⟩, ⟨568, false, (616059/1000000)⟩, ⟨468, false, (293563/500000)⟩, ⟨359, true, (32127/200000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86811/100000)⟩, ⟨345, false, (23431620619/50000000000)⟩, ⟨258, false, (206176759683/250000000000)⟩, ⟨248, false, (325564622919/500000000000)⟩, ⟨234, false, (16278017421/25000000000)⟩, ⟨45, false, (41253587129/62500000000)⟩, ⟨13, false, (325564622919/500000000000)⟩, ⟨35, false, (437511/500000)⟩, ⟨29, false, (358121406201/687500000000)⟩, ⟨25, false, (336184695647/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13189/100000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (26568379381/50000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (530837/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (85101629509/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (530837/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (266455090059/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 8, 12, 14, 20, 21, 24, 26, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [23, 40, 47, 13, 8, 17, 33], ⟨579, true, (106213/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [23, 33, 44, 48, 7, 5, 13], ⟨57, true, (1159/3125)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,6, true⟩, [24, 34, 45, 49, 58, 56, 3], ⟨67, true, (100797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [23, 37, 41, 43, 8, 58], ⟨37, true, (37223/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [24, 38, 42, 44, 14, 52, 50], ⟨127, true, (1183/3125)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [21, 34, 37, 19, 16, 5, 54], ⟨237, true, (139913/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [21, 35, 36, 8, 18, 7], ⟨78, true, (128049/1000000)⟩⟩, ⟨.polynomial 27, [4, 36], ⟨58, true, (700647/1000000)⟩⟩]
def state22 : List Endpoint := [⟨58, true, (700647/1000000)⟩, ⟨78, true, (128049/1000000)⟩, ⟨237, true, (139913/1000000)⟩, ⟨127, true, (1183/3125)⟩, ⟨37, true, (37223/200000)⟩, ⟨67, true, (100797/1000000)⟩, ⟨57, true, (1159/3125)⟩, ⟨579, true, (106213/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 28, [4, 15, 48], ⟨34, true, (80989/200000)⟩⟩, ⟨.polynomial 32, [54, 53, 12], ⟨129, true, (154427/500000)⟩⟩, ⟨.polynomial 2, [67, 2, 16, 19, 36], ⟨28, true, (114927/1000000)⟩⟩, ⟨.polynomial 5, [2, 49, 66, 51, 31], ⟨37, true, (186117/1000000)⟩⟩, ⟨.polynomial 16, [51, 56, 43, 12, 29, 57, 30], ⟨256, true, (114337/1000000)⟩⟩, ⟨.polynomial 35, [55, 8, 48, 7, 52, 60, 32], ⟨257, true, (99923/500000)⟩⟩, ⟨.polynomial 17, [18, 50, 67, 55, 68, 53, 39], ⟨456, true, (12999/62500)⟩⟩, ⟨.polynomial 18, [21, 47, 7, 62, 4, 49, 36], ⟨47, true, (125837/1000000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (125837/1000000)⟩, ⟨456, true, (12999/62500)⟩, ⟨257, true, (99923/500000)⟩, ⟨256, true, (114337/1000000)⟩, ⟨37, true, (186117/1000000)⟩, ⟨28, true, (114927/1000000)⟩, ⟨129, true, (154427/500000)⟩, ⟨34, true, (80989/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨47, true, (125837/1000000)⟩, ⟨456, true, (12999/62500)⟩, ⟨257, true, (99923/500000)⟩, ⟨256, true, (114337/1000000)⟩, ⟨37, true, (186117/1000000)⟩, ⟨129, true, (154427/500000)⟩, ⟨58, true, (700647/1000000)⟩, ⟨78, true, (128049/1000000)⟩, ⟨57, true, (1159/3125)⟩, ⟨579, true, (106213/1000000)⟩, ⟨568, false, (616059/1000000)⟩, ⟨45, false, (41253587129/62500000000)⟩, ⟨29, false, (358121406201/687500000000)⟩, ⟨25, false, (336184695647/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (266455090059/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 6, 8, 9, 14, 15, 31, 40, 43, 44, 45, 46, 47, 48, 52, 53, 54, 56, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 20, [4, 0, 21], ⟨34, true, (202477/500000)⟩⟩, ⟨.polynomial 22, [1, 8, 18], ⟨48, true, (173443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [15, 5, 31, 34, 29, 7, 18], ⟨169, true, (15357/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [15, 25, 29, 35, 11, 5, 12], ⟨567, true, (85091/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [15, 5, 33, 34, 3, 35], ⟨36, true, (66071/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [16, 6, 34, 35, 3, 11], ⟨68, true, (73797/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [16, 20, 21, 2, 12, 0], ⟨78, true, (2561/20000)⟩⟩, ⟨.polynomial 38, [2, 35, 25], ⟨13, true, (159071/500000)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (159071/500000)⟩, ⟨78, true, (2561/20000)⟩, ⟨68, true, (73797/500000)⟩, ⟨36, true, (66071/500000)⟩, ⟨567, true, (85091/500000)⟩, ⟨169, true, (15357/125000)⟩, ⟨48, true, (173443/500000)⟩, ⟨34, true, (202477/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [31, 30, 5], ⟨129, true, (38607/125000)⟩⟩]
def state25 : List Endpoint := [⟨129, true, (38607/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-159071/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-700647/1000000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-38607/125000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-73797/500000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-2561/20000),[])]
def factor12 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (159071/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((159071/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (700647/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((700647/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (38607/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((38607/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (73797/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((73797/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (2561/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((2561/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((124003/1000000),(100859/200000)), ((31253/250000),(58099/125000)), ((66901/125000),(218747/250000)), ((33179/62500),(86789/100000)), ((33179/62500),(218747/250000)), ((33179/62500),(86789/100000)), ((31253/250000),(11061/25000)), ((271597/1000000),(127521/200000)), ((312719/500000),(437493/500000)), ((252053/1000000),(637603/1000000)), ((406117/500000),1), ((124003/1000000),(227157/500000)), ((171051/1000000),(31657/55000)), ((728853/1000000),1)]

def box0 : Box := [((15499/125000),(504529/1000000)), ((62489/500000),(58117/125000)), ((66883/125000),(437511/500000)), ((530837/1000000),(86811/100000)), ((265403/500000),(437511/500000)), ((530837/1000000),(867919/1000000)), ((62489/500000),(88509/200000)), ((135587/500000),(318921/500000)), ((312583/500000),(218761/250000)), ((251699/1000000),(637979/1000000)), ((812129/1000000),1), ((15499/125000),(11359/25000)), ((170909/1000000),(31657/55000)), ((182189/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(15499/125000)⟩, ⟨1,0,false,(504529/1000000)⟩, ⟨2,11,false,(11359/25000)⟩, ⟨3,11,true,(15499/125000)⟩, ⟨4,12,true,(170909/1000000)⟩, ⟨5,10,true,(812129/1000000)⟩, ⟨6,5,false,(867919/1000000)⟩, ⟨6,13,true,(182189/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15499/125000),(504529/1000000)), ((62489/500000),(58117/125000)), ((66883/125000),(437511/500000)), ((530837/1000000),(86811/100000)), ((265403/500000),(437511/500000)), ((530837/1000000),(867919/1000000)), ((31253/250000),(442489/1000000)), ((135793/500000),(637639/1000000)), ((156337/250000),(43751/50000)), ((126021/500000),(127567/200000)), ((812129/1000000),1), ((15499/125000),(11359/25000)), ((170909/1000000),(31657/55000)), ((182189/250000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(31253/250000)⟩, ⟨8,7,false,(637639/1000000)⟩, ⟨9,7,true,(135793/500000)⟩, ⟨10,8,false,(43751/50000)⟩, ⟨11,9,true,(126021/500000)⟩, ⟨12,9,false,(127567/200000)⟩, ⟨13,6,false,(442489/1000000)⟩, ⟨14,8,true,(156337/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15499/125000),(504529/1000000)), ((31253/250000),(116203/250000)), ((133797/250000),(218747/250000)), ((530837/1000000),(867919/1000000)), ((530837/1000000),(218747/250000)), ((33179/62500),(867919/1000000)), ((31253/250000),(442489/1000000)), ((135793/500000),(637639/1000000)), ((156337/250000),(43751/50000)), ((126021/500000),(127567/200000)), ((812129/1000000),1), ((15499/125000),(11359/25000)), ((170909/1000000),(31657/55000)), ((182189/250000),1)]
def cutGroup2 : List Cut := [⟨15,3,false,(867919/1000000)⟩, ⟨16,2,false,(218747/250000)⟩, ⟨17,4,false,(218747/250000)⟩, ⟨18,1,true,(31253/250000)⟩, ⟨19,4,true,(530837/1000000)⟩, ⟨20,2,true,(133797/250000)⟩, ⟨20,5,true,(33179/62500)⟩, ⟨21,1,false,(116203/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124003/1000000),(126081/250000)), ((31253/250000),(116203/250000)), ((133797/250000),(218747/250000)), ((33179/62500),(867919/1000000)), ((530837/1000000),(218747/250000)), ((33179/62500),(86789/100000)), ((31253/250000),(442489/1000000)), ((135793/500000),(637639/1000000)), ((156337/250000),(43751/50000)), ((126021/500000),(127567/200000)), ((812211/1000000),1), ((124003/1000000),(454331/1000000)), ((85517/500000),(31657/55000)), ((182189/250000),1)]
def cutGroup3 : List Cut := [⟨21,3,true,(33179/62500)⟩, ⟨0,0,true,(124003/1000000)⟩, ⟨1,0,false,(126081/250000)⟩, ⟨2,11,false,(454331/1000000)⟩, ⟨3,11,true,(124003/1000000)⟩, ⟨4,12,true,(85517/500000)⟩, ⟨5,10,true,(812211/1000000)⟩, ⟨6,5,false,(86789/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124003/1000000),(126081/250000)), ((31253/250000),(116203/250000)), ((133797/250000),(218747/250000)), ((33179/62500),(867919/1000000)), ((530837/1000000),(218747/250000)), ((33179/62500),(86789/100000)), ((31253/250000),(11061/25000)), ((271597/1000000),(127521/200000)), ((625413/1000000),(437493/500000)), ((252053/1000000),(159407/250000)), ((812211/1000000),1), ((124003/1000000),(454331/1000000)), ((85517/500000),(31657/55000)), ((728853/1000000),1)]
def cutGroup4 : List Cut := [⟨6,13,true,(728853/1000000)⟩, ⟨8,7,false,(127521/200000)⟩, ⟨9,7,true,(271597/1000000)⟩, ⟨10,8,false,(437493/500000)⟩, ⟨11,9,true,(252053/1000000)⟩, ⟨12,9,false,(159407/250000)⟩, ⟨13,6,false,(11061/25000)⟩, ⟨14,8,true,(625413/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124003/1000000),(100859/200000)), ((31253/250000),(58099/125000)), ((66901/125000),(218747/250000)), ((33179/62500),(86789/100000)), ((33179/62500),(218747/250000)), ((33179/62500),(86789/100000)), ((31253/250000),(11061/25000)), ((271597/1000000),(127521/200000)), ((625413/1000000),(437493/500000)), ((252053/1000000),(159407/250000)), ((406117/500000),1), ((124003/1000000),(227157/500000)), ((171051/1000000),(31657/55000)), ((728853/1000000),1)]
def cutGroup5 : List Cut := [⟨15,3,false,(86789/100000)⟩, ⟨19,4,true,(33179/62500)⟩, ⟨20,2,true,(66901/125000)⟩, ⟨21,1,false,(58099/125000)⟩, ⟨1,0,false,(100859/200000)⟩, ⟨2,11,false,(227157/500000)⟩, ⟨4,12,true,(171051/1000000)⟩, ⟨5,10,true,(406117/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨12,9,false,(637603/1000000)⟩, ⟨14,8,true,(312719/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  exact coordinate_bounds p hbox hs hstate25


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpmpmmmp
