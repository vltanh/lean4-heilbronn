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

/-! The scalar contradiction of the HA/RE route Rmpmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmmm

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

def facts : List SFact := [Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (1,7,8) false, Bracket.fact (7,9,2) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,5) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb21 := (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (7,9,2) true) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 3, false, true⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩]) ht16 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 4 5 7 8
def clause : Clause := [[(-1,[457, 38]), (-1,[578, 34]), (-1,[478, 35]), (1,[458, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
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
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 8 2 3 4 7
def clause : Clause := [[(-1,[234, 578]), (-1,[347, 258]), (-1,[247, 358]), (1,[237, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(-1,[34, 578]), (1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(-1,[135, 378]), (-1,[357, 138]), (1,[358, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(1,[357, 48]), (-1,[578, 34]), (-1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (1,[245, 36]), (-1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 5 2 4 1 9
def clause : Clause := [[(-1,[124, 359]), (-1,[149, 235]), (-1,[129, 345]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (-1,[235, 46]), (1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(1,[37, 479]), (-1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(1,[234, 479]), (-1,[247, 349]), (-1,[249, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 9 0 3 4 5
def clause : Clause := [[(-1,[34, 569]), (-1,[345, 69]), (-1,[45, 369]), (1,[35, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,5,7,8⟩
def clause : Clause := [[(-1,[45, 478]), (-1,[47, 458]), (1,[48, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 3 4 6 9
def clause : Clause := [[(-1,[346, 59]), (1,[469, 35]), (-1,[369, 45]), (-1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [[(-1,[457]), (-1,[478]), (1,[458]), (-1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 7 8 2 3 4 5
def clause : Clause := [[(-1,[234, 578]), (1,[345, 278]), (-1,[245, 378]), (-1,[235, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(1,[245, 68]), (-1,[458, 26]), (-1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(1,[345, 678]), (-1,[456, 378]), (-1,[356, 478]), (-1,[346, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 47, 39], ⟨237, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [63, 58, 62, 59, 17], ⟨36, true, (122101/1000000)⟩⟩, ⟨.polynomial 2, [63, 35, 62, 37, 19], ⟨358, true, (102133/1000000)⟩⟩, ⟨.polynomial 3, [54, 39, 53, 44, 7], ⟨235, true, (257411/1000000)⟩⟩, ⟨.polynomial 4, [54, 42, 53, 44, 16], ⟨138, true, (2279/20000)⟩⟩, ⟨.polynomial 5, [45, 40, 44, 41, 10], ⟨137, true, (209467/1000000)⟩⟩, ⟨.polynomial 6, [54, 45, 53, 46, 18], ⟨147, true, (149273/1000000)⟩⟩, ⟨.polynomial 7, [55, 36, 53, 38, 7], ⟨245, true, (242017/1000000)⟩⟩]
def state0 : List Endpoint := [⟨245, true, (242017/1000000)⟩, ⟨147, true, (149273/1000000)⟩, ⟨137, true, (209467/1000000)⟩, ⟨138, true, (2279/20000)⟩, ⟨235, true, (257411/1000000)⟩, ⟨358, true, (102133/1000000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨237, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 33, 44, 36, 10], ⟨359, true, (159901/1000000)⟩⟩, ⟨.polynomial 9, [57, 43, 53, 49, 19], ⟨146, true, (149273/1000000)⟩⟩, ⟨.polynomial 10, [55, 44, 54, 46, 20], ⟨156, true, (61177/500000)⟩⟩, ⟨.polynomial 11, [61, 36, 54, 47, 18], ⟨139, true, (210237/1000000)⟩⟩, ⟨.polynomial 12, [60, 37, 55, 43, 19], ⟨149, true, (1583/15625)⟩⟩, ⟨.polynomial 13, [43, 73, 37, 75, 40, 74, 14], ⟨37, true, (114339/500000)⟩⟩, ⟨.polynomial 14, [64, 72, 48, 80, 58, 76, 29], ⟨236, true, (97733/1000000)⟩⟩, ⟨.polynomial 15, [51, 57, 40, 0, 6, 59, 18], ⟨256, true, (21223/200000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (21223/200000)⟩, ⟨236, true, (97733/1000000)⟩, ⟨37, true, (114339/500000)⟩, ⟨149, true, (1583/15625)⟩, ⟨139, true, (210237/1000000)⟩, ⟨156, true, (61177/500000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨359, true, (159901/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 50, 73, 56, 74, 52, 34], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 17, [71, 5, 69, 51, 70, 11, 35], ⟨679, true, (19691/200000)⟩⟩, ⟨.polynomial 18, [10, 13, 47, 68, 64, 54, 22], ⟨258, true, (144437/500000)⟩⟩, ⟨.polynomial 19, [49, 51, 43, 56, 46, 10, 20], ⟨379, true, (126529/1000000)⟩⟩, ⟨.polynomial 20, [44, 60, 53, 51, 17, 13, 20], ⟨357, true, (100919/1000000)⟩⟩, ⟨.polynomial 21, [88, 51, 82, 68, 86, 60, 32], ⟨47, true, (111363/1000000)⟩⟩, ⟨.polynomial 22, [73, 46, 61, 3, 69, 19, 23], ⟨237, true, (79691/500000)⟩⟩, ⟨.polynomial 23, [85, 47, 82, 56, 84, 50, 28], ⟨78, true, (113431/500000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (113431/500000)⟩, ⟨237, true, (79691/500000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨357, true, (100919/1000000)⟩, ⟨379, true, (126529/1000000)⟩, ⟨258, true, (144437/500000)⟩, ⟨679, true, (19691/200000)⟩, ⟨456, true, (188587/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [55, 57, 60, 51, 64, 48, 29], ⟨178, true, (233889/1000000)⟩⟩, ⟨.polynomial 25, [89, 82, 9], ⟨25, true, (58423/200000)⟩⟩, ⟨.polynomial 26, [12, 4, 65], ⟨34, true, (433041/1000000)⟩⟩, ⟨.polynomial 27, [85, 84, 10], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 28, [82, 81, 10], ⟨79, true, (56891/200000)⟩⟩, ⟨.polynomial 29, [6, 76, 68], ⟨234, true, (172691/500000)⟩⟩, ⟨.polynomial 30, [69, 9, 60], ⟨345, true, (286919/1000000)⟩⟩, ⟨.polynomial 31, [70, 11, 57], ⟨349, true, (312529/1000000)⟩⟩]
def state3 : List Endpoint := [⟨349, true, (312529/1000000)⟩, ⟨345, true, (286919/1000000)⟩, ⟨234, true, (172691/500000)⟩, ⟨79, true, (56891/200000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (433041/1000000)⟩, ⟨25, true, (58423/200000)⟩, ⟨178, true, (233889/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [2], ⟨123, true, (172691/500000)⟩⟩, ⟨.polynomial 33, [2], ⟨135, false, (713081/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [56, 18, 91, 98, 89, 77, 59], ⟨169, true, (5919/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 77, 88, 99, 96, 31, 26], ⟨356, true, (121333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [56, 75, 14, 22, 91, 24, 23], ⟨179, true, (55483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [55, 71, 93, 35, 8, 17, 0], ⟨679, true, (27521/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [54, 21, 95, 96, 11, 99], ⟨36, true, (1083/8000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [54, 29, 95, 97, 106, 9, 6], ⟨236, true, (77671/500000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (77671/500000)⟩, ⟨36, true, (1083/8000)⟩, ⟨679, true, (27521/200000)⟩, ⟨179, true, (55483/500000)⟩, ⟨356, true, (121333/500000)⟩, ⟨169, true, (5919/50000)⟩, ⟨135, false, (713081/1000000)⟩, ⟨123, true, (172691/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [54, 67, 16, 18, 107, 10, 89], ⟨237, true, (84519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [53, 80, 88, 0, 105, 2, 99], ⟨67, true, (98971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [54, 81, 89, 1, 9, 46], ⟨137, false, (58081/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [55, 82, 90, 2, 86, 31, 30], ⟨179, true, (141699/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [51, 33, 88, 28, 93, 41, 39], ⟨368, true, (48359/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [51, 10, 87, 89, 15, 85, 13], ⟨346, true, (355337/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [52, 11, 88, 90, 93, 39, 72], ⟨467, true, (51151/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [48, 71, 74, 77, 20, 108, 107], ⟨37, true, (55553/200000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (55553/200000)⟩, ⟨467, true, (51151/500000)⟩, ⟨346, true, (355337/1000000)⟩, ⟨368, true, (48359/500000)⟩, ⟨179, true, (141699/1000000)⟩, ⟨137, false, (58081/100000)⟩, ⟨67, true, (98971/1000000)⟩, ⟨237, true, (84519/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨37, true, (55553/200000)⟩, ⟨467, true, (51151/500000)⟩, ⟨346, true, (355337/1000000)⟩, ⟨368, true, (48359/500000)⟩, ⟨179, true, (141699/1000000)⟩, ⟨137, false, (58081/100000)⟩, ⟨67, true, (98971/1000000)⟩, ⟨236, true, (77671/500000)⟩, ⟨679, true, (27521/200000)⟩, ⟨356, true, (121333/500000)⟩, ⟨169, true, (5919/50000)⟩, ⟨135, false, (713081/1000000)⟩, ⟨123, true, (172691/500000)⟩, ⟨349, true, (312529/1000000)⟩, ⟨345, true, (286919/1000000)⟩, ⟨234, true, (172691/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨25, true, (58423/200000)⟩, ⟨178, true, (233889/1000000)⟩, ⟨47, true, (111363/1000000)⟩, ⟨357, true, (100919/1000000)⟩, ⟨156, true, (61177/500000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨359, true, (159901/1000000)⟩, ⟨147, true, (149273/1000000)⟩, ⟨138, true, (2279/20000)⟩, ⟨237, false, (47399/100000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 26, 27, 37, 38, 39, 41, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 90, 92, 93, 95, 96, 97, 101, 103, 104, 105, 106, 108, 109, 111, 112, 115] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,5, false⟩, [28, 49, 52, 55, 42, 40], ⟨57, false, (38551/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [29, 50, 53, 56, 64, 61, 26], ⟨137, true, (155867/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [30, 51, 54, 57, 4, 11, 5], ⟨367, true, (192957/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [31, 52, 55, 58, 16, 26, 60], ⟨379, true, (10071/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [32, 53, 56, 59, 26, 25, 52], ⟨167, true, (113369/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [32, 23, 57, 29, 20, 17, 74], ⟨237, true, (50641/250000)⟩⟩, ⟨.polynomial 34, [6, 25, 68], ⟨34, true, (30133/62500)⟩⟩, ⟨.polynomial 35, [79, 13, 2], ⟨17, true, (15267/50000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (15267/50000)⟩, ⟨34, true, (30133/62500)⟩, ⟨237, true, (50641/250000)⟩, ⟨167, true, (113369/1000000)⟩, ⟨379, true, (10071/62500)⟩, ⟨367, true, (192957/1000000)⟩, ⟨137, true, (155867/500000)⟩, ⟨57, false, (38551/62500)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [14, 78, 16], ⟨79, true, (41197/125000)⟩⟩, ⟨.polynomial 0, [3, 76, 71], ⟨234, true, (97141/250000)⟩⟩, ⟨.polynomial 37, [75, 74, 20], ⟨129, true, (15219/50000)⟩⟩, ⟨.polynomial 38, [73, 9, 35], ⟨134, true, (554007/1000000)⟩⟩, ⟨.polynomial 39, [74, 9, 13], ⟨346, true, (388259/1000000)⟩⟩, ⟨.polynomial 40, [75, 9, 64], ⟨349, true, (5424/15625)⟩⟩, ⟨.polynomial 3, [4, 74, 26, 28, 45], ⟨235, true, (10871/31250)⟩⟩, ⟨.polynomial 41, [27, 73, 84, 13, 41], ⟨138, true, (12893/100000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (12893/100000)⟩, ⟨235, true, (10871/31250)⟩, ⟨349, true, (5424/15625)⟩, ⟨346, true, (388259/1000000)⟩, ⟨134, true, (554007/1000000)⟩, ⟨129, true, (15219/50000)⟩, ⟨234, true, (97141/250000)⟩, ⟨79, true, (41197/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [30, 75, 3, 76, 47], ⟨356, true, (26507/100000)⟩⟩, ⟨.polynomial 43, [77, 75, 37, 1, 22], ⟨358, true, (107213/1000000)⟩⟩, ⟨.polynomial 6, [86, 80, 85, 6, 57], ⟨147, true, (76351/500000)⟩⟩, ⟨.polynomial 8, [33, 69, 79, 72, 48], ⟨359, true, (161467/1000000)⟩⟩, ⟨.polynomial 11, [32, 70, 9, 80, 54], ⟨139, true, (29247/125000)⟩⟩, ⟨.polynomial 44, [9, 71, 0, 77, 32], ⟨149, true, (56389/500000)⟩⟩, ⟨.polynomial 45, [71, 15, 80, 38, 4, 41, 63], ⟨357, true, (121667/1000000)⟩⟩, ⟨.polynomial 46, [13, 96, 37, 101, 8, 97, 59], ⟨36, true, (143903/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (143903/1000000)⟩, ⟨357, true, (121667/1000000)⟩, ⟨149, true, (56389/500000)⟩, ⟨139, true, (29247/125000)⟩, ⟨359, true, (161467/1000000)⟩, ⟨147, true, (76351/500000)⟩, ⟨358, true, (107213/1000000)⟩, ⟨356, true, (26507/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [84, 88, 74, 31, 4, 89, 54], ⟨256, true, (11409/100000)⟩⟩, ⟨.polynomial 47, [93, 5, 3, 10, 14, 39, 36], ⟨249, true, (148713/500000)⟩⟩, ⟨.polynomial 16, [42, 85, 99, 14, 100, 86, 70], ⟨456, true, (102743/500000)⟩⟩, ⟨.polynomial 48, [5, 34, 16, 14, 1, 86, 62], ⟨369, true, (23297/125000)⟩⟩, ⟨.polynomial 49, [107, 1, 13, 102, 45, 15, 73], ⟨246, true, (188111/1000000)⟩⟩, ⟨.polynomial 21, [108, 84, 105, 96, 46, 91, 67], ⟨47, true, (112983/1000000)⟩⟩, ⟨.polynomial 25, [108, 103, 5], ⟨25, true, (30009/100000)⟩⟩, ⟨.polynomial 26, [31, 1, 93], ⟨34, true, (120937/250000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (120937/250000)⟩, ⟨25, true, (30009/100000)⟩, ⟨47, true, (112983/1000000)⟩, ⟨246, true, (188111/1000000)⟩, ⟨369, true, (23297/125000)⟩, ⟨456, true, (102743/500000)⟩, ⟨249, true, (148713/500000)⟩, ⟨256, true, (11409/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨34, true, (120937/250000)⟩, ⟨25, true, (30009/100000)⟩, ⟨47, true, (112983/1000000)⟩, ⟨246, true, (188111/1000000)⟩, ⟨369, true, (23297/125000)⟩, ⟨456, true, (102743/500000)⟩, ⟨256, true, (11409/100000)⟩, ⟨36, true, (143903/1000000)⟩, ⟨357, true, (121667/1000000)⟩, ⟨149, true, (56389/500000)⟩, ⟨359, true, (161467/1000000)⟩, ⟨147, true, (76351/500000)⟩, ⟨356, true, (26507/100000)⟩, ⟨138, true, (12893/100000)⟩, ⟨235, true, (10871/31250)⟩, ⟨349, true, (5424/15625)⟩, ⟨129, true, (15219/50000)⟩, ⟨234, true, (97141/250000)⟩, ⟨79, true, (41197/125000)⟩, ⟨17, true, (15267/50000)⟩, ⟨237, true, (50641/250000)⟩, ⟨379, true, (10071/62500)⟩, ⟨137, true, (155867/500000)⟩, ⟨57, false, (38551/62500)⟩, ⟨179, true, (141699/1000000)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 26, 28, 30, 31, 36, 53, 58, 60, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [7, 64, 4], ⟨39, true, (423279/1000000)⟩⟩, ⟨.polynomial 27, [69, 68, 6], ⟨45, true, (195743/500000)⟩⟩, ⟨.polynomial 30, [59, 10, 52], ⟨345, true, (307667/1000000)⟩⟩, ⟨.polynomial 51, [60, 25, 14], ⟨134, true, (139359/250000)⟩⟩, ⟨.polynomial 52, [23, 27], ⟨15, true, (24247/200000)⟩⟩, ⟨.polynomial 32, [22], ⟨123, true, (97141/250000)⟩⟩, ⟨.polynomial 53, [2], ⟨145, false, (110641/250000)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (692333/1000000)⟩⟩]
def state10 : List Endpoint := [⟨135, false, (692333/1000000)⟩, ⟨145, false, (110641/250000)⟩, ⟨123, true, (97141/250000)⟩, ⟨15, true, (24247/200000)⟩, ⟨134, true, (139359/250000)⟩, ⟨345, true, (307667/1000000)⟩, ⟨45, true, (195743/500000)⟩, ⟨39, true, (423279/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [51, 14, 75, 80, 73, 24, 53], ⟨169, true, (121843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 63, 75, 16, 27, 30, 33], ⟨679, true, (170911/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [48, 15, 77, 78, 83, 27, 24], ⟨236, true, (170401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [47, 68, 72, 31, 83, 18, 79], ⟨67, true, (25043/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [48, 69, 73, 32, 6, 41], ⟨137, false, (287363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [49, 70, 74, 33, 75, 9], ⟨147, true, (30637/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [48, 68, 73, 3, 76, 10], ⟨146, true, (30637/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 0, 74, 18, 78, 71, 28], ⟨368, true, (100711/1000000)⟩⟩]
def state11 : List Endpoint := [⟨368, true, (100711/1000000)⟩, ⟨146, true, (30637/200000)⟩, ⟨147, true, (30637/200000)⟩, ⟨137, false, (287363/500000)⟩, ⟨67, true, (25043/250000)⟩, ⟨236, true, (170401/1000000)⟩, ⟨679, true, (170911/1000000)⟩, ⟨169, true, (121843/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [47, 7, 74, 75, 33, 12, 31], ⟨346, true, (48859/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [48, 8, 75, 76, 78, 3, 63], ⟨467, true, (102949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [48, 68, 26, 75, 72, 3, 43], ⟨167, true, (114373/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [46, 63, 66, 69, 19, 89, 88], ⟨37, true, (289827/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [47, 64, 67, 70, 37, 34, 83], ⟨237, true, (111969/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [48, 65, 68, 71, 17, 76, 34], ⟨137, true, (20387/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [49, 66, 69, 72, 5, 34, 6], ⟨367, true, (3263/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [50, 67, 70, 73, 38, 33, 75], ⟨379, true, (169741/1000000)⟩⟩]
def state12 : List Endpoint := [⟨379, true, (169741/1000000)⟩, ⟨367, true, (3263/15625)⟩, ⟨137, true, (20387/62500)⟩, ⟨237, true, (111969/500000)⟩, ⟨37, true, (289827/1000000)⟩, ⟨167, true, (114373/1000000)⟩, ⟨467, true, (102949/1000000)⟩, ⟨346, true, (48859/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [4, 26, 81], ⟨34, true, (49581/100000)⟩⟩, ⟨.polynomial 35, [91, 13, 6], ⟨17, true, (61509/200000)⟩⟩, ⟨.polynomial 36, [14, 90, 16], ⟨79, true, (364083/1000000)⟩⟩, ⟨.polynomial 0, [6, 88, 84], ⟨234, true, (204969/500000)⟩⟩, ⟨.polynomial 37, [87, 86, 19], ⟨129, true, (307843/1000000)⟩⟩, ⟨.polynomial 38, [86, 7, 15], ⟨134, true, (572377/1000000)⟩⟩, ⟨.polynomial 39, [87, 7, 12], ⟨346, true, (404781/1000000)⟩⟩, ⟨.polynomial 54, [100, 7, 30, 84, 70], ⟨389, true, (97269/1000000)⟩⟩]
def state13 : List Endpoint := [⟨389, true, (97269/1000000)⟩, ⟨346, true, (404781/1000000)⟩, ⟨134, true, (572377/1000000)⟩, ⟨129, true, (307843/1000000)⟩, ⟨234, true, (204969/500000)⟩, ⟨79, true, (364083/1000000)⟩, ⟨17, true, (61509/200000)⟩, ⟨34, true, (49581/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨389, true, (97269/1000000)⟩, ⟨346, true, (404781/1000000)⟩, ⟨134, true, (572377/1000000)⟩, ⟨129, true, (307843/1000000)⟩, ⟨234, true, (204969/500000)⟩, ⟨79, true, (364083/1000000)⟩, ⟨17, true, (61509/200000)⟩, ⟨34, true, (49581/100000)⟩, ⟨379, true, (169741/1000000)⟩, ⟨137, true, (20387/62500)⟩, ⟨237, true, (111969/500000)⟩, ⟨37, true, (289827/1000000)⟩, ⟨137, false, (287363/500000)⟩, ⟨236, true, (170401/1000000)⟩, ⟨135, false, (692333/1000000)⟩, ⟨145, false, (110641/250000)⟩, ⟨123, true, (97141/250000)⟩, ⟨15, true, (24247/200000)⟩, ⟨345, true, (307667/1000000)⟩, ⟨45, true, (195743/500000)⟩, ⟨25, true, (30009/100000)⟩, ⟨47, true, (112983/1000000)⟩, ⟨357, true, (121667/1000000)⟩, ⟨149, true, (56389/500000)⟩, ⟨359, true, (161467/1000000)⟩, ⟨57, false, (38551/62500)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 19, 21, 24, 25, 26, 27, 29, 30, 33, 34, 40, 41, 42, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [4, 54, 16, 18, 30], ⟨235, true, (384121/1000000)⟩⟩, ⟨.polynomial 41, [17, 53, 63, 10, 28], ⟨138, true, (140239/1000000)⟩⟩, ⟨.polynomial 43, [56, 54, 24, 0, 14], ⟨358, true, (115397/1000000)⟩⟩, ⟨.polynomial 6, [64, 59, 63, 5, 40], ⟨147, true, (155291/1000000)⟩⟩, ⟨.polynomial 55, [3, 50, 63, 28, 18], ⟨259, true, (8161/62500)⟩⟩, ⟨.polynomial 8, [23, 51, 59, 53, 20], ⟨359, true, (175957/1000000)⟩⟩, ⟨.polynomial 56, [22, 29, 9, 8, 39], ⟨139, true, (251027/1000000)⟩⟩, ⟨.polynomial 44, [9, 53, 0, 58, 21], ⟨149, true, (121667/1000000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (121667/1000000)⟩, ⟨139, true, (251027/1000000)⟩, ⟨359, true, (175957/1000000)⟩, ⟨259, true, (8161/62500)⟩, ⟨147, true, (155291/1000000)⟩, ⟨358, true, (115397/1000000)⟩, ⟨138, true, (140239/1000000)⟩, ⟨235, true, (384121/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 57, [29, 16, 13, 64, 48], ⟨479, true, (46771/500000)⟩⟩, ⟨.polynomial 45, [54, 16, 61, 28, 6, 30, 47], ⟨357, true, (63451/500000)⟩⟩, ⟨.polynomial 58, [12, 76, 63, 29, 11, 27, 52], ⟨146, true, (79129/500000)⟩⟩, ⟨.polynomial 46, [15, 77, 29, 82, 10, 78, 45], ⟨36, true, (154923/1000000)⟩⟩, ⟨.polynomial 15, [66, 69, 58, 25, 6, 70, 41], ⟨256, true, (118073/1000000)⟩⟩, ⟨.polynomial 47, [74, 7, 5, 12, 16, 31, 27], ⟨249, true, (169461/500000)⟩⟩, ⟨.polynomial 16, [33, 67, 80, 16, 81, 68, 55], ⟨456, true, (42091/200000)⟩⟩, ⟨.polynomial 48, [7, 28, 18, 16, 1, 68, 48], ⟨369, true, (100891/500000)⟩⟩]
def state15 : List Endpoint := [⟨369, true, (100891/500000)⟩, ⟨456, true, (42091/200000)⟩, ⟨249, true, (169461/500000)⟩, ⟨256, true, (118073/1000000)⟩, ⟨36, true, (154923/1000000)⟩, ⟨146, true, (79129/500000)⟩, ⟨357, true, (63451/500000)⟩, ⟨479, true, (46771/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [88, 1, 15, 83, 36, 17, 58], ⟨246, true, (100837/500000)⟩⟩, ⟨.polynomial 21, [89, 67, 86, 77, 37, 73, 53], ⟨47, true, (7123/62500)⟩⟩, ⟨.polynomial 25, [89, 84, 5], ⟨25, true, (304073/1000000)⟩⟩, ⟨.polynomial 26, [30, 1, 75], ⟨34, true, (99359/200000)⟩⟩, ⟨.polynomial 50, [8, 83, 4], ⟨39, true, (89941/200000)⟩⟩, ⟨.polynomial 27, [88, 87, 6], ⟨45, true, (79291/200000)⟩⟩, ⟨.polynomial 30, [78, 12, 72], ⟨345, true, (156451/500000)⟩⟩, ⟨.polynomial 51, [79, 32, 19], ⟨134, true, (574483/1000000)⟩⟩]
def state16 : List Endpoint := [⟨134, true, (574483/1000000)⟩, ⟨345, true, (156451/500000)⟩, ⟨45, true, (79291/200000)⟩, ⟨39, true, (89941/200000)⟩, ⟨34, true, (99359/200000)⟩, ⟨25, true, (304073/1000000)⟩, ⟨47, true, (7123/62500)⟩, ⟨246, true, (100837/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [80, 32, 15], ⟨349, true, (356283/1000000)⟩⟩, ⟨.polynomial 52, [31, 50], ⟨15, true, (122111/1000000)⟩⟩, ⟨.polynomial 32, [30], ⟨123, true, (204969/500000)⟩⟩, ⟨.polynomial 53, [3], ⟨145, false, (425517/1000000)⟩⟩, ⟨.polynomial 33, [5], ⟨135, false, (343549/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [73, 16, 95, 100, 93, 32, 75], ⟨169, true, (30579/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [69, 15, 96, 97, 102, 34, 29], ⟨236, true, (22313/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [68, 87, 91, 41, 102, 19, 98], ⟨67, true, (4069/40000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (4069/40000)⟩, ⟨236, true, (22313/125000)⟩, ⟨169, true, (30579/250000)⟩, ⟨135, false, (343549/500000)⟩, ⟨145, false, (425517/1000000)⟩, ⟨123, true, (204969/500000)⟩, ⟨15, true, (122111/1000000)⟩, ⟨349, true, (356283/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [69, 88, 92, 42, 5, 62], ⟨137, false, (285857/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [70, 89, 93, 43, 94, 9], ⟨147, true, (155587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [71, 90, 94, 44, 20, 9], ⟨479, true, (48981/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [70, 88, 93, 4, 30, 29, 81], ⟨569, true, (3437/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 25, 94, 19, 98, 91, 34], ⟨368, true, (103869/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [69, 7, 94, 95, 36, 91, 31], ⟨356, true, (279687/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [70, 8, 95, 96, 98, 4, 3], ⟨467, true, (52083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [70, 89, 29, 95, 92, 28, 65], ⟨167, true, (116411/1000000)⟩⟩]
def state18 : List Endpoint := [⟨167, true, (116411/1000000)⟩, ⟨467, true, (52083/500000)⟩, ⟨356, true, (279687/1000000)⟩, ⟨368, true, (103869/1000000)⟩, ⟨569, true, (3437/31250)⟩, ⟨479, true, (48981/500000)⟩, ⟨147, true, (155587/1000000)⟩, ⟨137, false, (285857/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨167, true, (116411/1000000)⟩, ⟨467, true, (52083/500000)⟩, ⟨356, true, (279687/1000000)⟩, ⟨368, true, (103869/1000000)⟩, ⟨569, true, (3437/31250)⟩, ⟨479, true, (48981/500000)⟩, ⟨147, true, (155587/1000000)⟩, ⟨137, false, (285857/500000)⟩, ⟨67, true, (4069/40000)⟩, ⟨236, true, (22313/125000)⟩, ⟨169, true, (30579/250000)⟩, ⟨135, false, (343549/500000)⟩, ⟨145, false, (425517/1000000)⟩, ⟨123, true, (204969/500000)⟩, ⟨15, true, (122111/1000000)⟩, ⟨349, true, (356283/1000000)⟩, ⟨134, true, (574483/1000000)⟩, ⟨345, true, (156451/500000)⟩, ⟨45, true, (79291/200000)⟩, ⟨39, true, (89941/200000)⟩, ⟨34, true, (99359/200000)⟩, ⟨25, true, (304073/1000000)⟩, ⟨47, true, (7123/62500)⟩, ⟨249, true, (169461/500000)⟩, ⟨357, true, (63451/500000)⟩, ⟨149, true, (121667/1000000)⟩, ⟨359, true, (175957/1000000)⟩, ⟨138, true, (140239/1000000)⟩, ⟨235, true, (384121/1000000)⟩, ⟨389, true, (97269/1000000)⟩, ⟨346, true, (404781/1000000)⟩, ⟨234, true, (204969/500000)⟩, ⟨57, false, (38551/62500)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 30, 32, 34, 38, 39, 40, 41, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [35, 52, 54, 57, 20, 76, 75], ⟨37, true, (292931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [36, 53, 55, 58, 32, 29, 70], ⟨237, true, (118823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [37, 54, 56, 59, 18, 63, 29], ⟨137, true, (21011/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [38, 55, 57, 60, 33, 5, 6], ⟨367, true, (108637/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [39, 56, 58, 61, 19, 30, 33], ⟨379, true, (88801/500000)⟩⟩, ⟨.polynomial 34, [4, 27, 68], ⟨34, true, (499899/1000000)⟩⟩, ⟨.polynomial 35, [78, 14, 6], ⟨17, true, (9723/31250)⟩⟩, ⟨.polynomial 0, [5, 74, 70], ⟨234, true, (211823/500000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (211823/500000)⟩, ⟨17, true, (9723/31250)⟩, ⟨34, true, (499899/1000000)⟩, ⟨379, true, (88801/500000)⟩, ⟨367, true, (108637/500000)⟩, ⟨137, true, (21011/62500)⟩, ⟨237, true, (118823/500000)⟩, ⟨37, true, (292931/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 37, [73, 72, 18], ⟨129, true, (77079/250000)⟩⟩, ⟨.polynomial 38, [72, 6, 15], ⟨134, true, (584763/1000000)⟩⟩, ⟨.polynomial 39, [73, 6, 11], ⟨346, true, (10361/25000)⟩⟩, ⟨.polynomial 40, [74, 6, 16], ⟨349, true, (92141/250000)⟩⟩, ⟨.polynomial 54, [87, 7, 31, 71, 59], ⟨389, true, (102893/1000000)⟩⟩, ⟨.polynomial 3, [5, 74, 26, 30, 50], ⟨235, true, (100589/250000)⟩⟩, ⟨.polynomial 41, [27, 73, 83, 11, 48], ⟨138, true, (18299/125000)⟩⟩, ⟨.polynomial 42, [32, 75, 4, 76, 52], ⟨356, true, (283649/1000000)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (283649/1000000)⟩, ⟨138, true, (18299/125000)⟩, ⟨235, true, (100589/250000)⟩, ⟨389, true, (102893/1000000)⟩, ⟨349, true, (92141/250000)⟩, ⟨346, true, (10361/25000)⟩, ⟨134, true, (584763/1000000)⟩, ⟨129, true, (77079/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 43, [77, 75, 40, 1, 23], ⟨358, true, (23731/200000)⟩⟩, ⟨.polynomial 59, [84, 5, 40, 80, 61], ⟨479, true, (24923/250000)⟩⟩, ⟨.polynomial 8, [35, 71, 79, 73, 30], ⟨359, true, (3683/20000)⟩⟩, ⟨.polynomial 56, [32, 44, 10, 9, 59], ⟨139, true, (1313/5000)⟩⟩, ⟨.polynomial 44, [10, 73, 0, 78, 31], ⟨149, true, (126351/1000000)⟩⟩, ⟨.polynomial 45, [73, 15, 80, 39, 4, 43, 66], ⟨357, true, (25733/200000)⟩⟩, ⟨.polynomial 58, [12, 95, 82, 40, 11, 36, 71], ⟨146, true, (3237/20000)⟩⟩, ⟨.polynomial 46, [15, 96, 40, 101, 9, 97, 64], ⟨36, true, (160151/1000000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (160151/1000000)⟩, ⟨146, true, (3237/20000)⟩, ⟨357, true, (25733/200000)⟩, ⟨149, true, (126351/1000000)⟩, ⟨139, true, (1313/5000)⟩, ⟨359, true, (3683/20000)⟩, ⟨479, true, (24923/250000)⟩, ⟨358, true, (23731/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 15, [85, 88, 77, 33, 5, 89, 60], ⟨256, true, (120269/1000000)⟩⟩, ⟨.polynomial 47, [93, 6, 4, 11, 16, 42, 36], ⟨249, true, (356353/1000000)⟩⟩, ⟨.polynomial 16, [44, 86, 99, 16, 100, 87, 74], ⟨456, true, (212901/1000000)⟩⟩, ⟨.polynomial 48, [6, 36, 18, 16, 1, 87, 67], ⟨369, true, (104663/500000)⟩⟩, ⟨.polynomial 49, [107, 1, 14, 102, 49, 17, 77], ⟨246, true, (104529/500000)⟩⟩, ⟨.polynomial 21, [108, 86, 105, 96, 50, 92, 72], ⟨47, true, (5723/50000)⟩⟩, ⟨.polynomial 60, [91, 97, 96, 93, 43, 87, 73], ⟨147, true, (157873/1000000)⟩⟩, ⟨.polynomial 61, [25, 35, 48, 101, 49, 3, 80], ⟨469, true, (19061/100000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (19061/100000)⟩, ⟨147, true, (157873/1000000)⟩, ⟨47, true, (5723/50000)⟩, ⟨246, true, (104529/500000)⟩, ⟨369, true, (104663/500000)⟩, ⟨456, true, (212901/1000000)⟩, ⟨249, true, (356353/1000000)⟩, ⟨256, true, (120269/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨469, true, (19061/100000)⟩, ⟨147, true, (157873/1000000)⟩, ⟨47, true, (5723/50000)⟩, ⟨246, true, (104529/500000)⟩, ⟨456, true, (212901/1000000)⟩, ⟨249, true, (356353/1000000)⟩, ⟨256, true, (120269/1000000)⟩, ⟨36, true, (160151/1000000)⟩, ⟨146, true, (3237/20000)⟩, ⟨357, true, (25733/200000)⟩, ⟨149, true, (126351/1000000)⟩, ⟨359, true, (3683/20000)⟩, ⟨479, true, (24923/250000)⟩, ⟨356, true, (283649/1000000)⟩, ⟨138, true, (18299/125000)⟩, ⟨235, true, (100589/250000)⟩, ⟨389, true, (102893/1000000)⟩, ⟨134, true, (584763/1000000)⟩, ⟨129, true, (77079/250000)⟩, ⟨234, true, (211823/500000)⟩, ⟨17, true, (9723/31250)⟩, ⟨379, true, (88801/500000)⟩, ⟨137, true, (21011/62500)⟩, ⟨237, true, (118823/500000)⟩, ⟨37, true, (292931/1000000)⟩, ⟨169, true, (30579/250000)⟩, ⟨123, true, (204969/500000)⟩, ⟨57, false, (38551/62500)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 22, 23, 24, 25, 27, 29, 30, 31, 42, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 62, [19, 25, 17, 59, 26, 0, 35], ⟨369, true, (42063/200000)⟩⟩, ⟨.polynomial 25, [73, 69, 7], ⟨25, true, (306269/1000000)⟩⟩, ⟨.polynomial 26, [26, 4, 60], ⟨34, true, (500391/1000000)⟩⟩, ⟨.polynomial 63, [10, 71, 16], ⟨35, true, (671/1250)⟩⟩, ⟨.polynomial 50, [11, 69, 3], ⟨39, true, (231733/500000)⟩⟩, ⟨.polynomial 27, [74, 73, 9], ⟨45, true, (398901/1000000)⟩⟩, ⟨.polynomial 64, [75, 71, 6], ⟨49, true, (37661/100000)⟩⟩, ⟨.polynomial 30, [65, 16, 59], ⟨345, true, (62933/200000)⟩⟩]
def state23 : List Endpoint := [⟨345, true, (62933/200000)⟩, ⟨49, true, (37661/100000)⟩, ⟨45, true, (398901/1000000)⟩, ⟨39, true, (231733/500000)⟩, ⟨35, true, (671/1250)⟩, ⟨34, true, (500391/1000000)⟩, ⟨25, true, (306269/1000000)⟩, ⟨369, true, (42063/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [66, 30, 9], ⟨134, true, (587049/1000000)⟩⟩, ⟨.polynomial 31, [67, 30, 21], ⟨349, true, (185147/500000)⟩⟩, ⟨.polynomial 52, [30, 37], ⟨15, true, (123537/1000000)⟩⟩, ⟨.polynomial 32, [30], ⟨123, true, (211823/500000)⟩⟩, ⟨.polynomial 53, [3], ⟨145, false, (412951/1000000)⟩⟩, ⟨.polynomial 33, [5], ⟨135, false, (137067/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [60, 20, 82, 86, 80, 32, 62], ⟨169, true, (6119/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [58, 70, 82, 22, 8, 5, 25], ⟨469, true, (195989/1000000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (195989/1000000)⟩, ⟨169, true, (6119/50000)⟩, ⟨135, false, (137067/200000)⟩, ⟨145, false, (412951/1000000)⟩, ⟨123, true, (211823/500000)⟩, ⟨15, true, (123537/1000000)⟩, ⟨349, true, (185147/500000)⟩, ⟨134, true, (587049/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [57, 20, 84, 85, 89, 35, 31], ⟨236, true, (45749/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [56, 75, 79, 40, 5, 49], ⟨137, false, (284891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [57, 76, 80, 41, 23, 8], ⟨479, true, (12799/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 27, 79, 22, 83, 76, 33], ⟨368, true, (52867/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 5, 79, 80, 39, 11, 10], ⟨346, true, (417731/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [55, 6, 80, 81, 36, 77, 32], ⟨356, true, (144367/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [56, 7, 81, 82, 84, 23, 3], ⟨467, true, (26319/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [53, 70, 72, 75, 20, 19, 93], ⟨37, true, (147741/500000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (147741/500000)⟩, ⟨467, true, (26319/250000)⟩, ⟨356, true, (144367/500000)⟩, ⟨346, true, (417731/1000000)⟩, ⟨368, true, (52867/500000)⟩, ⟨479, true, (12799/125000)⟩, ⟨137, false, (284891/500000)⟩, ⟨236, true, (45749/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [54, 71, 73, 76, 43, 39, 88], ⟨237, true, (61311/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [55, 72, 74, 77, 16, 81, 39], ⟨137, true, (342391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [56, 73, 75, 78, 5, 4, 6], ⟨367, true, (55871/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [57, 74, 76, 79, 17, 38, 43], ⟨379, true, (23229/125000)⟩⟩, ⟨.polynomial 34, [4, 30, 86], ⟨34, true, (251471/500000)⟩⟩, ⟨.polynomial 65, [36, 97, 7], ⟨35, true, (108377/200000)⟩⟩, ⟨.polynomial 66, [99, 95, 14], ⟨49, true, (381989/1000000)⟩⟩, ⟨.polynomial 0, [6, 93, 89], ⟨234, true, (107811/250000)⟩⟩]
def state26 : List Endpoint := [⟨234, true, (107811/250000)⟩, ⟨49, true, (381989/1000000)⟩, ⟨35, true, (108377/200000)⟩, ⟨34, true, (251471/500000)⟩, ⟨379, true, (23229/125000)⟩, ⟨367, true, (55871/250000)⟩, ⟨137, true, (342391/1000000)⟩, ⟨237, true, (61311/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [92, 91, 17], ⟨129, true, (15419/50000)⟩⟩, ⟨.polynomial 38, [91, 7, 34], ⟨134, true, (37079/62500)⟩⟩, ⟨.polynomial 39, [92, 7, 11], ⟨346, true, (1318/3125)⟩⟩, ⟨.polynomial 40, [93, 7, 16], ⟨349, true, (47653/125000)⟩⟩, ⟨.polynomial 54, [106, 8, 31, 90, 78], ⟨389, true, (213/2000)⟩⟩, ⟨.polynomial 3, [5, 93, 25, 29, 69], ⟨235, true, (206347/500000)⟩⟩, ⟨.polynomial 41, [26, 92, 102, 12, 67], ⟨138, true, (150301/1000000)⟩⟩, ⟨.polynomial 43, [95, 93, 48, 0, 21], ⟨358, true, (120393/1000000)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (120393/1000000)⟩, ⟨138, true, (150301/1000000)⟩, ⟨235, true, (206347/500000)⟩, ⟨389, true, (213/2000)⟩, ⟨349, true, (47653/125000)⟩, ⟨346, true, (1318/3125)⟩, ⟨134, true, (37079/62500)⟩, ⟨129, true, (15419/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨358, true, (120393/1000000)⟩, ⟨138, true, (150301/1000000)⟩, ⟨235, true, (206347/500000)⟩, ⟨389, true, (213/2000)⟩, ⟨349, true, (47653/125000)⟩, ⟨346, true, (1318/3125)⟩, ⟨134, true, (37079/62500)⟩, ⟨129, true, (15419/50000)⟩, ⟨234, true, (107811/250000)⟩, ⟨49, true, (381989/1000000)⟩, ⟨35, true, (108377/200000)⟩, ⟨34, true, (251471/500000)⟩, ⟨379, true, (23229/125000)⟩, ⟨137, true, (342391/1000000)⟩, ⟨237, true, (61311/250000)⟩, ⟨37, true, (147741/500000)⟩, ⟨356, true, (144367/500000)⟩, ⟨236, true, (45749/250000)⟩, ⟨469, true, (195989/1000000)⟩, ⟨169, true, (6119/50000)⟩, ⟨135, false, (137067/200000)⟩, ⟨145, false, (412951/1000000)⟩, ⟨123, true, (211823/500000)⟩, ⟨15, true, (123537/1000000)⟩, ⟨345, true, (62933/200000)⟩, ⟨45, true, (398901/1000000)⟩, ⟨25, true, (306269/1000000)⟩, ⟨47, true, (5723/50000)⟩, ⟨249, true, (356353/1000000)⟩, ⟨149, true, (126351/1000000)⟩, ⟨57, false, (38551/62500)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 23, 24, 25, 26, 27, 28, 29, 32, 34, 38, 42, 45, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 59, [65, 4, 28, 61, 42], ⟨479, true, (25983/250000)⟩⟩, ⟨.polynomial 8, [25, 52, 60, 54, 22], ⟨359, true, (190151/1000000)⟩⟩, ⟨.polynomial 56, [24, 31, 9, 8, 40], ⟨139, true, (1349/5000)⟩⟩, ⟨.polynomial 44, [9, 54, 0, 59, 23], ⟨149, true, (129127/1000000)⟩⟩, ⟨.polynomial 45, [54, 15, 61, 29, 4, 31, 47], ⟨357, true, (25937/200000)⟩⟩, ⟨.polynomial 58, [11, 76, 63, 30, 10, 28, 52], ⟨146, true, (164717/1000000)⟩⟩, ⟨.polynomial 46, [14, 77, 30, 81, 8, 78, 45], ⟨36, true, (162921/1000000)⟩⟩, ⟨.polynomial 15, [66, 69, 58, 24, 5, 70, 41], ⟨256, true, (30421/250000)⟩⟩]
def state28 : List Endpoint := [⟨256, true, (30421/250000)⟩, ⟨36, true, (162921/1000000)⟩, ⟨146, true, (164717/1000000)⟩, ⟨357, true, (25937/200000)⟩, ⟨149, true, (129127/1000000)⟩, ⟨139, true, (1349/5000)⟩, ⟨359, true, (190151/1000000)⟩, ⟨479, true, (25983/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [74, 6, 4, 10, 15, 32, 28], ⟨249, true, (91577/250000)⟩⟩, ⟨.polynomial 16, [34, 67, 80, 15, 81, 68, 55], ⟨456, true, (214443/1000000)⟩⟩, ⟨.polynomial 21, [86, 65, 20, 75, 36, 71, 51], ⟨47, true, (116239/1000000)⟩⟩, ⟨.polynomial 60, [70, 76, 75, 72, 33, 66, 52], ⟨147, true, (79783/500000)⟩⟩, ⟨.polynomial 62, [20, 31, 18, 74, 34, 30, 50], ⟨369, true, (217889/1000000)⟩⟩, ⟨.polynomial 25, [88, 84, 5], ⟨25, true, (76921/250000)⟩⟩, ⟨.polynomial 26, [29, 3, 75], ⟨34, true, (504721/1000000)⟩⟩, ⟨.polynomial 63, [8, 86, 31], ⟨35, true, (108931/200000)⟩⟩]
def state29 : List Endpoint := [⟨35, true, (108931/200000)⟩, ⟨34, true, (504721/1000000)⟩, ⟨25, true, (76921/250000)⟩, ⟨369, true, (217889/1000000)⟩, ⟨147, true, (79783/500000)⟩, ⟨47, true, (116239/1000000)⟩, ⟨456, true, (214443/1000000)⟩, ⟨249, true, (91577/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [9, 84, 3], ⟨39, true, (47381/100000)⟩⟩, ⟨.polynomial 27, [89, 88, 7], ⟨45, true, (400443/1000000)⟩⟩, ⟨.polynomial 30, [79, 13, 73], ⟨345, true, (63137/200000)⟩⟩, ⟨.polynomial 51, [80, 32, 7], ⟨134, true, (594957/1000000)⟩⟩, ⟨.polynomial 31, [81, 32, 19], ⟨349, true, (95691/250000)⟩⟩, ⟨.polynomial 32, [29], ⟨123, true, (107811/250000)⟩⟩, ⟨.polynomial 53, [2], ⟨145, false, (405043/1000000)⟩⟩, ⟨.polynomial 33, [4], ⟨135, false, (136863/200000)⟩⟩]
def state30 : List Endpoint := [⟨135, false, (136863/200000)⟩, ⟨145, false, (405043/1000000)⟩, ⟨123, true, (107811/250000)⟩, ⟨349, true, (95691/250000)⟩, ⟨134, true, (594957/1000000)⟩, ⟨345, true, (63137/200000)⟩, ⟨45, true, (400443/1000000)⟩, ⟨39, true, (47381/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [73, 16, 95, 99, 93, 31, 75], ⟨169, true, (122389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [71, 83, 95, 18, 34, 4, 21], ⟨469, true, (100249/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [70, 16, 97, 98, 102, 34, 28], ⟨236, true, (92759/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [69, 88, 92, 41, 102, 20, 99], ⟨67, true, (25713/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [70, 89, 93, 42, 6, 63], ⟨137, false, (568711/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [71, 90, 94, 43, 20, 8], ⟨479, true, (6597/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [67, 5, 92, 93, 32, 89, 28], ⟨356, true, (29469/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [67, 86, 26, 92, 89, 25, 62], ⟨167, true, (59289/500000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (59289/500000)⟩, ⟨356, true, (29469/100000)⟩, ⟨479, true, (6597/62500)⟩, ⟨137, false, (568711/1000000)⟩, ⟨67, true, (25713/250000)⟩, ⟨236, true, (92759/500000)⟩, ⟨469, true, (100249/500000)⟩, ⟨169, true, (122389/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨167, true, (59289/500000)⟩, ⟨356, true, (29469/100000)⟩, ⟨479, true, (6597/62500)⟩, ⟨137, false, (568711/1000000)⟩, ⟨67, true, (25713/250000)⟩, ⟨236, true, (92759/500000)⟩, ⟨469, true, (100249/500000)⟩, ⟨169, true, (122389/1000000)⟩, ⟨135, false, (136863/200000)⟩, ⟨145, false, (405043/1000000)⟩, ⟨123, true, (107811/250000)⟩, ⟨349, true, (95691/250000)⟩, ⟨134, true, (594957/1000000)⟩, ⟨345, true, (63137/200000)⟩, ⟨45, true, (400443/1000000)⟩, ⟨39, true, (47381/100000)⟩, ⟨35, true, (108931/200000)⟩, ⟨34, true, (504721/1000000)⟩, ⟨25, true, (76921/250000)⟩, ⟨147, true, (79783/500000)⟩, ⟨47, true, (116239/1000000)⟩, ⟨249, true, (91577/250000)⟩, ⟨36, true, (162921/1000000)⟩, ⟨357, true, (25937/200000)⟩, ⟨149, true, (129127/1000000)⟩, ⟨359, true, (190151/1000000)⟩, ⟨138, true, (150301/1000000)⟩, ⟨235, true, (206347/500000)⟩, ⟨389, true, (213/2000)⟩, ⟨234, true, (107811/250000)⟩, ⟨57, false, (38551/62500)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 27, 28, 30, 33, 34, 35, 40, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [33, 50, 52, 55, 17, 16, 73], ⟨37, true, (298381/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [34, 51, 53, 56, 30, 28, 68], ⟨237, true, (249511/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [35, 52, 54, 57, 14, 61, 28], ⟨137, true, (346321/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [36, 53, 55, 58, 14, 28, 31], ⟨379, true, (192117/1000000)⟩⟩, ⟨.polynomial 34, [3, 24, 65], ⟨34, true, (25381/50000)⟩⟩, ⟨.polynomial 65, [27, 76, 6], ⟨35, true, (550611/1000000)⟩⟩, ⟨.polynomial 35, [76, 10, 6], ⟨17, true, (31443/100000)⟩⟩, ⟨.polynomial 0, [5, 72, 68], ⟨234, true, (435511/1000000)⟩⟩]
def state32 : List Endpoint := [⟨234, true, (435511/1000000)⟩, ⟨17, true, (31443/100000)⟩, ⟨35, true, (550611/1000000)⟩, ⟨34, true, (25381/50000)⟩, ⟨379, true, (192117/1000000)⟩, ⟨137, true, (346321/1000000)⟩, ⟨237, true, (249511/1000000)⟩, ⟨37, true, (298381/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 37, [71, 70, 15], ⟨129, true, (308389/1000000)⟩⟩, ⟨.polynomial 38, [70, 6, 28], ⟨134, true, (598887/1000000)⟩⟩, ⟨.polynomial 40, [71, 6, 12], ⟨349, true, (390669/1000000)⟩⟩, ⟨.polynomial 54, [84, 7, 26, 68, 56], ⟨389, true, (27307/250000)⟩⟩, ⟨.polynomial 3, [4, 71, 22, 25, 47], ⟨235, true, (209251/500000)⟩⟩, ⟨.polynomial 41, [23, 70, 80, 10, 45], ⟨138, true, (152563/1000000)⟩⟩, ⟨.polynomial 43, [73, 71, 37, 0, 17], ⟨358, true, (24281/200000)⟩⟩, ⟨.polynomial 59, [80, 4, 36, 76, 57], ⟨479, true, (53333/500000)⟩⟩]
def state33 : List Endpoint := [⟨479, true, (53333/500000)⟩, ⟨358, true, (24281/200000)⟩, ⟨138, true, (152563/1000000)⟩, ⟨235, true, (209251/500000)⟩, ⟨389, true, (27307/250000)⟩, ⟨349, true, (390669/1000000)⟩, ⟨134, true, (598887/1000000)⟩, ⟨129, true, (308389/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 8, [29, 67, 75, 69, 25], ⟨359, true, (97049/500000)⟩⟩, ⟨.polynomial 56, [27, 41, 8, 7, 55], ⟨139, true, (137123/500000)⟩⟩, ⟨.polynomial 44, [8, 69, 0, 74, 26], ⟨149, true, (65443/500000)⟩⟩, ⟨.polynomial 45, [69, 14, 76, 33, 4, 39, 62], ⟨357, true, (65447/500000)⟩⟩, ⟨.polynomial 46, [12, 91, 33, 95, 7, 92, 59], ⟨36, true, (82241/500000)⟩⟩, ⟨.polynomial 15, [80, 83, 72, 26, 4, 84, 55], ⟨256, true, (30639/250000)⟩⟩, ⟨.polynomial 47, [88, 5, 3, 9, 13, 35, 30], ⟨249, true, (5821/15625)⟩⟩, ⟨.polynomial 16, [37, 81, 94, 13, 95, 82, 69], ⟨456, true, (215453/1000000)⟩⟩]
def state34 : List Endpoint := [⟨456, true, (215453/1000000)⟩, ⟨249, true, (5821/15625)⟩, ⟨256, true, (30639/250000)⟩, ⟨36, true, (82241/500000)⟩, ⟨357, true, (65447/500000)⟩, ⟨149, true, (65443/500000)⟩, ⟨139, true, (137123/500000)⟩, ⟨359, true, (97049/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 21, [100, 79, 18, 89, 42, 85, 65], ⟨47, true, (29373/250000)⟩⟩, ⟨.polynomial 60, [84, 90, 89, 86, 35, 80, 66], ⟨147, true, (32101/200000)⟩⟩, ⟨.polynomial 62, [18, 33, 16, 88, 36, 32, 64], ⟨369, true, (55751/250000)⟩⟩, ⟨.polynomial 23, [22, 77, 41, 84, 21, 79, 63], ⟨78, true, (288429/1000000)⟩⟩, ⟨.polynomial 25, [103, 99, 6], ⟨25, true, (77139/250000)⟩⟩, ⟨.polynomial 26, [28, 4, 90], ⟨34, true, (508873/1000000)⟩⟩, ⟨.polynomial 63, [9, 101, 31], ⟨35, true, (138043/250000)⟩⟩, ⟨.polynomial 50, [10, 99, 4], ⟨39, true, (240243/500000)⟩⟩]
def state35 : List Endpoint := [⟨39, true, (240243/500000)⟩, ⟨35, true, (138043/250000)⟩, ⟨34, true, (508873/1000000)⟩, ⟨25, true, (77139/250000)⟩, ⟨78, true, (288429/1000000)⟩, ⟨369, true, (55751/250000)⟩, ⟨147, true, (32101/200000)⟩, ⟨47, true, (29373/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨39, true, (240243/500000)⟩, ⟨35, true, (138043/250000)⟩, ⟨34, true, (508873/1000000)⟩, ⟨25, true, (77139/250000)⟩, ⟨78, true, (288429/1000000)⟩, ⟨369, true, (55751/250000)⟩, ⟨147, true, (32101/200000)⟩, ⟨47, true, (29373/250000)⟩, ⟨456, true, (215453/1000000)⟩, ⟨249, true, (5821/15625)⟩, ⟨256, true, (30639/250000)⟩, ⟨36, true, (82241/500000)⟩, ⟨357, true, (65447/500000)⟩, ⟨149, true, (65443/500000)⟩, ⟨359, true, (97049/500000)⟩, ⟨479, true, (53333/500000)⟩, ⟨138, true, (152563/1000000)⟩, ⟨235, true, (209251/500000)⟩, ⟨389, true, (27307/250000)⟩, ⟨129, true, (308389/1000000)⟩, ⟨234, true, (435511/1000000)⟩, ⟨17, true, (31443/100000)⟩, ⟨379, true, (192117/1000000)⟩, ⟨137, true, (346321/1000000)⟩, ⟨237, true, (249511/1000000)⟩, ⟨57, false, (38551/62500)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 23, 24, 25, 28, 29, 30, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 27, [67, 66, 8], ⟨45, true, (401453/1000000)⟩⟩, ⟨.polynomial 30, [57, 13, 51], ⟨345, true, (158447/500000)⟩⟩, ⟨.polynomial 51, [58, 25, 8], ⟨134, true, (299913/500000)⟩⟩, ⟨.polynomial 31, [59, 25, 18], ⟨349, true, (391783/1000000)⟩⟩, ⟨.polynomial 52, [25, 29], ⟨15, true, (24969/200000)⟩⟩, ⟨.polynomial 32, [25], ⟨123, true, (435511/1000000)⟩⟩, ⟨.polynomial 53, [3], ⟨145, false, (200087/500000)⟩⟩, ⟨.polynomial 33, [5], ⟨135, false, (341553/500000)⟩⟩]
def state36 : List Endpoint := [⟨135, false, (341553/500000)⟩, ⟨145, false, (200087/500000)⟩, ⟨123, true, (435511/1000000)⟩, ⟨15, true, (24969/200000)⟩, ⟨349, true, (391783/1000000)⟩, ⟨134, true, (299913/500000)⟩, ⟨345, true, (158447/500000)⟩, ⟨45, true, (401453/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [52, 18, 74, 78, 72, 27, 54], ⟨169, true, (12239/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [48, 17, 75, 76, 80, 29, 26], ⟨236, true, (37387/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,5, false⟩, [48, 57, 14, 17, 9, 59], ⟨457, true, (23279/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [48, 67, 71, 35, 5, 41], ⟨137, false, (56811/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [49, 68, 72, 36, 21, 8], ⟨479, true, (53851/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [45, 4, 70, 71, 33, 10, 9], ⟨346, true, (435687/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [46, 5, 71, 72, 31, 68, 28], ⟨356, true, (29839/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [43, 60, 62, 4, 17, 16, 83], ⟨37, true, (301157/1000000)⟩⟩]
def state37 : List Endpoint := [⟨37, true, (301157/1000000)⟩, ⟨356, true, (29839/100000)⟩, ⟨346, true, (435687/1000000)⟩, ⟨479, true, (53851/500000)⟩, ⟨137, false, (56811/100000)⟩, ⟨457, true, (23279/250000)⟩, ⟨236, true, (37387/200000)⟩, ⟨169, true, (12239/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [44, 61, 63, 5, 36, 33, 78], ⟨237, true, (251907/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [45, 62, 64, 6, 14, 71, 33], ⟨137, true, (69733/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [46, 63, 65, 7, 14, 32, 36], ⟨379, true, (196631/1000000)⟩⟩, ⟨.polynomial 34, [3, 26, 75], ⟨34, true, (511649/1000000)⟩⟩, ⟨.polynomial 65, [31, 86, 5], ⟨35, true, (17371/31250)⟩⟩, ⟨.polynomial 0, [4, 81, 77], ⟨234, true, (437907/1000000)⟩⟩, ⟨.polynomial 37, [80, 79, 13], ⟨129, true, (30839/100000)⟩⟩, ⟨.polynomial 67, [79, 35, 12], ⟨345, true, (31701/100000)⟩⟩]
def state38 : List Endpoint := [⟨345, true, (31701/100000)⟩, ⟨129, true, (30839/100000)⟩, ⟨234, true, (437907/1000000)⟩, ⟨35, true, (17371/31250)⟩, ⟨34, true, (511649/1000000)⟩, ⟨379, true, (196631/1000000)⟩, ⟨137, true, (69733/200000)⟩, ⟨237, true, (251907/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [80, 6, 30], ⟨134, true, (60217/100000)⟩⟩, ⟨.polynomial 40, [81, 6, 12], ⟨349, true, (397333/1000000)⟩⟩, ⟨.polynomial 68, [15, 73, 71], ⟨458, true, (69779/250000)⟩⟩, ⟨.polynomial 54, [95, 8, 27, 79, 67], ⟨389, true, (111063/1000000)⟩⟩, ⟨.polynomial 3, [6, 82, 22, 4, 58], ⟨235, true, (84429/200000)⟩⟩, ⟨.polynomial 41, [23, 81, 91, 11, 56], ⟨138, true, (7693/50000)⟩⟩, ⟨.polynomial 43, [84, 82, 42, 0, 18], ⟨358, true, (122157/1000000)⟩⟩, ⟨.polynomial 69, [30, 78, 38, 4, 69], ⟨457, true, (46567/500000)⟩⟩]
def state39 : List Endpoint := [⟨457, true, (46567/500000)⟩, ⟨358, true, (122157/1000000)⟩, ⟨138, true, (7693/50000)⟩, ⟨235, true, (84429/200000)⟩, ⟨389, true, (111063/1000000)⟩, ⟨458, true, (69779/250000)⟩, ⟨349, true, (397333/1000000)⟩, ⟨134, true, (60217/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [92, 6, 41, 88, 69], ⟨479, true, (27121/250000)⟩⟩, ⟨.polynomial 70, [32, 79, 28, 81, 26], ⟨59, true, (122311/1000000)⟩⟩, ⟨.polynomial 8, [10, 80, 88, 82, 27], ⟨359, true, (196767/1000000)⟩⟩, ⟨.polynomial 56, [29, 48, 12, 10, 68], ⟨139, true, (34613/125000)⟩⟩, ⟨.polynomial 44, [11, 82, 0, 87, 28], ⟨149, true, (26409/200000)⟩⟩, ⟨.polynomial 45, [82, 17, 89, 36, 6, 44, 75], ⟨357, true, (32959/250000)⟩⟩, ⟨.polynomial 58, [13, 104, 91, 37, 24, 33, 80], ⟨146, true, (84273/500000)⟩⟩, ⟨.polynomial 71, [25, 5, 44, 38, 13, 105, 81], ⟨469, true, (205097/1000000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (205097/1000000)⟩, ⟨146, true, (84273/500000)⟩, ⟨357, true, (32959/250000)⟩, ⟨149, true, (26409/200000)⟩, ⟨139, true, (34613/125000)⟩, ⟨359, true, (196767/1000000)⟩, ⟨59, true, (122311/1000000)⟩, ⟨479, true, (27121/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨469, true, (205097/1000000)⟩, ⟨146, true, (84273/500000)⟩, ⟨357, true, (32959/250000)⟩, ⟨149, true, (26409/200000)⟩, ⟨359, true, (196767/1000000)⟩, ⟨479, true, (27121/250000)⟩, ⟨457, true, (46567/500000)⟩, ⟨138, true, (7693/50000)⟩, ⟨235, true, (84429/200000)⟩, ⟨389, true, (111063/1000000)⟩, ⟨134, true, (60217/100000)⟩, ⟨345, true, (31701/100000)⟩, ⟨129, true, (30839/100000)⟩, ⟨234, true, (437907/1000000)⟩, ⟨35, true, (17371/31250)⟩, ⟨34, true, (511649/1000000)⟩, ⟨379, true, (196631/1000000)⟩, ⟨137, true, (69733/200000)⟩, ⟨237, true, (251907/1000000)⟩, ⟨37, true, (301157/1000000)⟩, ⟨356, true, (29839/100000)⟩, ⟨236, true, (37387/200000)⟩, ⟨169, true, (12239/100000)⟩, ⟨135, false, (341553/500000)⟩, ⟨123, true, (435511/1000000)⟩, ⟨45, true, (401453/1000000)⟩, ⟨25, true, (77139/250000)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 5, 7, 8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 34, 39, 43, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 46, [13, 65, 11, 69, 8, 66, 35], ⟨36, true, (165517/1000000)⟩⟩, ⟨.polynomial 15, [54, 57, 48, 22, 5, 58, 31], ⟨256, true, (61553/500000)⟩⟩, ⟨.polynomial 47, [62, 6, 5, 10, 14, 13, 25], ⟨249, true, (188643/500000)⟩⟩, ⟨.polynomial 16, [28, 55, 68, 13, 69, 56, 45], ⟨456, true, (108029/500000)⟩⟩, ⟨.polynomial 21, [74, 10, 18, 63, 30, 59, 41], ⟨47, true, (59133/500000)⟩⟩, ⟨.polynomial 60, [58, 64, 63, 60, 29, 11, 42], ⟨147, true, (161109/1000000)⟩⟩, ⟨.polynomial 62, [19, 28, 16, 62, 30, 6, 40], ⟨369, true, (56737/250000)⟩⟩, ⟨.polynomial 23, [22, 53, 32, 58, 21, 55, 39], ⟨78, true, (58093/200000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (58093/200000)⟩, ⟨369, true, (56737/250000)⟩, ⟨147, true, (161109/1000000)⟩, ⟨47, true, (59133/500000)⟩, ⟨456, true, (108029/500000)⟩, ⟨249, true, (188643/500000)⟩, ⟨256, true, (61553/500000)⟩, ⟨36, true, (165517/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 25, [77, 73, 6], ⟨25, true, (154553/500000)⟩⟩, ⟨.polynomial 26, [28, 4, 64], ⟨34, true, (512423/1000000)⟩⟩, ⟨.polynomial 63, [9, 75, 30], ⟨35, true, (556907/1000000)⟩⟩, ⟨.polynomial 50, [10, 73, 4], ⟨39, true, (97093/200000)⟩⟩, ⟨.polynomial 27, [78, 77, 8], ⟨45, true, (201029/500000)⟩⟩, ⟨.polynomial 72, [79, 77, 14], ⟨14, true, (177273/500000)⟩⟩, ⟨.polynomial 30, [69, 16, 20], ⟨345, true, (31797/100000)⟩⟩, ⟨.polynomial 51, [70, 32, 9], ⟨134, true, (301387/500000)⟩⟩]
def state42 : List Endpoint := [⟨134, true, (301387/500000)⟩, ⟨345, true, (31797/100000)⟩, ⟨14, true, (177273/500000)⟩, ⟨45, true, (201029/500000)⟩, ⟨39, true, (97093/200000)⟩, ⟨35, true, (556907/1000000)⟩, ⟨34, true, (512423/1000000)⟩, ⟨25, true, (154553/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 31, [71, 32, 21], ⟨349, true, (79623/200000)⟩⟩, ⟨.polynomial 73, [23, 65, 63], ⟨458, true, (139567/500000)⟩⟩, ⟨.polynomial 74, [4, 58], ⟨15, true, (25067/200000)⟩⟩, ⟨.polynomial 32, [32], ⟨123, true, (437907/1000000)⟩⟩, ⟨.polynomial 53, [4], ⟨145, false, (198613/500000)⟩⟩, ⟨.polynomial 33, [6], ⟨135, false, (68203/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [67, 20, 87, 91, 85, 34, 69], ⟨169, true, (122391/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 19, 88, 89, 93, 36, 31], ⟨236, true, (23473/125000)⟩⟩]
def state43 : List Endpoint := [⟨236, true, (23473/125000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨135, false, (68203/100000)⟩, ⟨145, false, (198613/500000)⟩, ⟨123, true, (437907/1000000)⟩, ⟨15, true, (25067/200000)⟩, ⟨458, true, (139567/500000)⟩, ⟨349, true, (79623/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 4,5, false⟩, [63, 72, 16, 19, 11, 6], ⟨457, true, (46749/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [63, 80, 84, 43, 5, 56], ⟨137, false, (567773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [64, 81, 85, 44, 23, 9], ⟨479, true, (54631/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [60, 4, 83, 84, 40, 11, 10], ⟨346, true, (440603/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [61, 5, 84, 85, 36, 81, 32], ⟨356, true, (30083/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [58, 75, 77, 4, 19, 18, 96], ⟨37, true, (303127/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [59, 76, 78, 5, 43, 38, 91], ⟨237, true, (7917/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [60, 77, 79, 6, 15, 84, 38], ⟨137, true, (175023/500000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (175023/500000)⟩, ⟨237, true, (7917/31250)⟩, ⟨37, true, (303127/1000000)⟩, ⟨356, true, (30083/100000)⟩, ⟨346, true, (440603/1000000)⟩, ⟨479, true, (54631/500000)⟩, ⟨137, false, (567773/1000000)⟩, ⟨457, true, (46749/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨137, true, (175023/500000)⟩, ⟨237, true, (7917/31250)⟩, ⟨37, true, (303127/1000000)⟩, ⟨356, true, (30083/100000)⟩, ⟨346, true, (440603/1000000)⟩, ⟨479, true, (54631/500000)⟩, ⟨137, false, (567773/1000000)⟩, ⟨457, true, (46749/500000)⟩, ⟨236, true, (23473/125000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨135, false, (68203/100000)⟩, ⟨145, false, (198613/500000)⟩, ⟨123, true, (437907/1000000)⟩, ⟨15, true, (25067/200000)⟩, ⟨349, true, (79623/200000)⟩, ⟨45, true, (201029/500000)⟩, ⟨39, true, (97093/200000)⟩, ⟨25, true, (154553/500000)⟩, ⟨369, true, (56737/250000)⟩, ⟨147, true, (161109/1000000)⟩, ⟨47, true, (59133/500000)⟩, ⟨249, true, (188643/500000)⟩, ⟨36, true, (165517/1000000)⟩, ⟨357, true, (32959/250000)⟩, ⟨149, true, (26409/200000)⟩, ⟨359, true, (196767/1000000)⟩, ⟨389, true, (111063/1000000)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 23, 25, 26, 27, 29, 31, 34, 35, 36, 41, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [29, 45, 47, 7, 14, 25, 26], ⟨379, true, (99867/500000)⟩⟩, ⟨.polynomial 34, [3, 21, 55], ⟨34, true, (514393/1000000)⟩⟩, ⟨.polynomial 65, [24, 65, 5], ⟨35, true, (559347/1000000)⟩⟩, ⟨.polynomial 0, [4, 61, 57], ⟨234, true, (27459/62500)⟩⟩, ⟨.polynomial 37, [60, 59, 13], ⟨129, true, (308391/1000000)⟩⟩, ⟨.polynomial 67, [59, 28, 12], ⟨345, true, (159167/500000)⟩⟩, ⟨.polynomial 38, [60, 6, 25], ⟨134, true, (120831/200000)⟩⟩, ⟨.polynomial 40, [61, 6, 12], ⟨349, true, (100499/250000)⟩⟩]
def state45 : List Endpoint := [⟨349, true, (100499/250000)⟩, ⟨134, true, (120831/200000)⟩, ⟨345, true, (159167/500000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨234, true, (27459/62500)⟩, ⟨35, true, (559347/1000000)⟩, ⟨34, true, (514393/1000000)⟩, ⟨379, true, (99867/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 68, [15, 55, 53], ⟨458, true, (139749/500000)⟩⟩, ⟨.polynomial 54, [74, 8, 25, 59, 50], ⟨389, true, (112389/1000000)⟩⟩, ⟨.polynomial 3, [6, 62, 22, 4, 41], ⟨235, true, (424541/1000000)⟩⟩, ⟨.polynomial 41, [23, 61, 71, 11, 39], ⟨138, true, (154601/1000000)⟩⟩, ⟨.polynomial 43, [64, 62, 35, 0, 18], ⟨358, true, (122657/1000000)⟩⟩, ⟨.polynomial 69, [28, 60, 33, 4, 52], ⟨457, true, (18711/200000)⟩⟩, ⟨.polynomial 59, [72, 6, 35, 68, 52], ⟨479, true, (109809/1000000)⟩⟩, ⟨.polynomial 75, [32, 9, 30, 4, 58], ⟨245, true, (153503/500000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (153503/500000)⟩, ⟨479, true, (109809/1000000)⟩, ⟨457, true, (18711/200000)⟩, ⟨358, true, (122657/1000000)⟩, ⟨138, true, (154601/1000000)⟩, ⟨235, true, (424541/1000000)⟩, ⟨389, true, (112389/1000000)⟩, ⟨458, true, (139749/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 70, [31, 62, 29, 64, 27], ⟨59, true, (4939/40000)⟩⟩, ⟨.polynomial 8, [11, 63, 69, 65, 28], ⟨359, true, (99269/500000)⟩⟩, ⟨.polynomial 56, [30, 42, 13, 11, 52], ⟨139, true, (13927/50000)⟩⟩, ⟨.polynomial 44, [12, 65, 0, 68, 29], ⟨149, true, (6641/50000)⟩⟩, ⟨.polynomial 45, [65, 18, 70, 35, 7, 40, 59], ⟨357, true, (132453/1000000)⟩⟩, ⟨.polynomial 58, [14, 84, 72, 36, 25, 34, 64], ⟨146, true, (21221/125000)⟩⟩, ⟨.polynomial 71, [26, 5, 40, 37, 14, 85, 65], ⟨469, true, (104413/500000)⟩⟩, ⟨.polynomial 46, [19, 86, 17, 90, 12, 87, 58], ⟨36, true, (83121/500000)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (83121/500000)⟩, ⟨469, true, (104413/500000)⟩, ⟨146, true, (21221/125000)⟩, ⟨357, true, (132453/1000000)⟩, ⟨149, true, (6641/50000)⟩, ⟨139, true, (13927/50000)⟩, ⟨359, true, (99269/500000)⟩, ⟨59, true, (4939/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 15, [76, 79, 70, 32, 6, 80, 54], ⟨256, true, (123459/1000000)⟩⟩, ⟨.polynomial 47, [84, 7, 5, 14, 20, 19, 35], ⟨249, true, (190401/500000)⟩⟩, ⟨.polynomial 16, [41, 77, 89, 19, 90, 78, 68], ⟨456, true, (216423/1000000)⟩⟩, ⟨.polynomial 21, [95, 13, 24, 85, 44, 81, 64], ⟨47, true, (23763/200000)⟩⟩, ⟨.polynomial 60, [80, 86, 85, 82, 40, 14, 65], ⟨147, true, (161651/1000000)⟩⟩, ⟨.polynomial 62, [25, 38, 22, 84, 41, 6, 63], ⟨369, true, (28723/125000)⟩⟩, ⟨.polynomial 23, [28, 75, 45, 80, 27, 77, 62], ⟨78, true, (58363/200000)⟩⟩, ⟨.polynomial 76, [27, 76, 15, 81, 20, 78, 63], ⟨278, true, (57881/250000)⟩⟩]
def state48 : List Endpoint := [⟨278, true, (57881/250000)⟩, ⟨78, true, (58363/200000)⟩, ⟨369, true, (28723/125000)⟩, ⟨147, true, (161651/1000000)⟩, ⟨47, true, (23763/200000)⟩, ⟨456, true, (216423/1000000)⟩, ⟨249, true, (190401/500000)⟩, ⟨256, true, (123459/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨278, true, (57881/250000)⟩, ⟨78, true, (58363/200000)⟩, ⟨369, true, (28723/125000)⟩, ⟨147, true, (161651/1000000)⟩, ⟨47, true, (23763/200000)⟩, ⟨456, true, (216423/1000000)⟩, ⟨249, true, (190401/500000)⟩, ⟨256, true, (123459/1000000)⟩, ⟨36, true, (83121/500000)⟩, ⟨146, true, (21221/125000)⟩, ⟨357, true, (132453/1000000)⟩, ⟨149, true, (6641/50000)⟩, ⟨359, true, (99269/500000)⟩, ⟨479, true, (109809/1000000)⟩, ⟨457, true, (18711/200000)⟩, ⟨138, true, (154601/1000000)⟩, ⟨235, true, (424541/1000000)⟩, ⟨389, true, (112389/1000000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨234, true, (27459/62500)⟩, ⟨379, true, (99867/500000)⟩, ⟨137, true, (175023/500000)⟩, ⟨237, true, (7917/31250)⟩, ⟨37, true, (303127/1000000)⟩, ⟨356, true, (30083/100000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨156, true, (61177/500000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨37, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 17, 18, 20, 21, 22, 27, 28, 31, 32, 33, 34, 35, 41, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 25, [65, 61, 7], ⟨25, true, (309459/1000000)⟩⟩, ⟨.polynomial 26, [24, 5, 54], ⟨34, true, (257471/500000)⟩⟩, ⟨.polynomial 63, [10, 63, 26], ⟨35, true, (70009/125000)⟩⟩, ⟨.polynomial 50, [11, 62, 5], ⟨39, true, (244513/500000)⟩⟩, ⟨.polynomial 27, [66, 65, 9], ⟨45, true, (402423/1000000)⟩⟩, ⟨.polynomial 72, [67, 65, 14], ⟨14, true, (44471/125000)⟩⟩, ⟨.polynomial 77, [62, 6, 52], ⟨248, true, (104381/250000)⟩⟩, ⟨.polynomial 78, [14, 62, 33], ⟨125, true, (338813/1000000)⟩⟩]
def state49 : List Endpoint := [⟨125, true, (338813/1000000)⟩, ⟨248, true, (104381/250000)⟩, ⟨14, true, (44471/125000)⟩, ⟨45, true, (402423/1000000)⟩, ⟨39, true, (244513/500000)⟩, ⟨35, true, (70009/125000)⟩, ⟨34, true, (257471/500000)⟩, ⟨25, true, (309459/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 30, [61, 18, 22], ⟨345, true, (9969/31250)⟩⟩, ⟨.polynomial 51, [62, 30, 12], ⟨134, true, (604697/1000000)⟩⟩, ⟨.polynomial 31, [63, 30, 23], ⟨349, true, (402543/1000000)⟩⟩, ⟨.polynomial 73, [25, 57, 55], ⟨458, true, (55911/200000)⟩⟩, ⟨.polynomial 74, [6, 51], ⟨15, true, (125767/1000000)⟩⟩, ⟨.polynomial 32, [32], ⟨123, true, (27459/62500)⟩⟩, ⟨.polynomial 53, [4], ⟨145, false, (395303/1000000)⟩⟩, ⟨.polynomial 33, [6], ⟨135, false, (21281/31250)⟩⟩]
def state50 : List Endpoint := [⟨135, false, (21281/31250)⟩, ⟨145, false, (395303/1000000)⟩, ⟨123, true, (27459/62500)⟩, ⟨15, true, (125767/1000000)⟩, ⟨458, true, (55911/200000)⟩, ⟨349, true, (402543/1000000)⟩, ⟨134, true, (604697/1000000)⟩, ⟨345, true, (9969/31250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 70, 75, 81, 13, 32, 28], ⟨356, true, (302603/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [56, 22, 78, 79, 83, 36, 33], ⟨236, true, (188323/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,5, false⟩, [56, 64, 19, 22, 13, 6], ⟨457, true, (93813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [56, 72, 75, 41, 5, 49], ⟨137, false, (56757/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [57, 73, 76, 42, 26, 9], ⟨479, true, (55191/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [56, 71, 76, 3, 13, 72], ⟨156, true, (122379/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 47, 76, 77, 41, 12, 11], ⟨346, true, (443967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [51, 67, 69, 4, 21, 20, 86], ⟨37, true, (1903/6250)⟩⟩]
def state51 : List Endpoint := [⟨37, true, (1903/6250)⟩, ⟨346, true, (443967/1000000)⟩, ⟨156, true, (122379/1000000)⟩, ⟨479, true, (55191/500000)⟩, ⟨137, false, (56757/100000)⟩, ⟨457, true, (93813/1000000)⟩, ⟨236, true, (188323/1000000)⟩, ⟨356, true, (302603/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [52, 68, 70, 5, 43, 40, 82], ⟨237, true, (15891/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [53, 69, 71, 6, 15, 76, 40], ⟨137, true, (87723/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [54, 70, 72, 7, 15, 38, 43], ⟨379, true, (12619/62500)⟩⟩, ⟨.polynomial 34, [3, 31, 80], ⟨34, true, (103259/200000)⟩⟩, ⟨.polynomial 65, [36, 89, 11], ⟨35, true, (112369/200000)⟩⟩, ⟨.polynomial 0, [4, 85, 82], ⟨234, true, (6879/15625)⟩⟩, ⟨.polynomial 79, [37, 85, 8], ⟨125, true, (169419/500000)⟩⟩, ⟨.polynomial 67, [84, 41, 12], ⟨345, true, (159633/500000)⟩⟩]
def state52 : List Endpoint := [⟨345, true, (159633/500000)⟩, ⟨125, true, (169419/500000)⟩, ⟨234, true, (6879/15625)⟩, ⟨35, true, (112369/200000)⟩, ⟨34, true, (103259/200000)⟩, ⟨379, true, (12619/62500)⟩, ⟨137, true, (87723/250000)⟩, ⟨237, true, (15891/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 38, [85, 6, 35], ⟨134, true, (605543/1000000)⟩⟩, ⟨.polynomial 40, [86, 6, 12], ⟨349, true, (202643/500000)⟩⟩, ⟨.polynomial 68, [15, 80, 78], ⟨458, true, (279813/1000000)⟩⟩, ⟨.polynomial 54, [98, 8, 31, 84, 75], ⟨389, true, (113329/1000000)⟩⟩, ⟨.polynomial 3, [6, 87, 22, 4, 66], ⟨235, true, (213041/500000)⟩⟩, ⟨.polynomial 41, [23, 86, 95, 11, 64], ⟨138, true, (155049/1000000)⟩⟩, ⟨.polynomial 43, [89, 87, 48, 0, 18], ⟨358, true, (122973/1000000)⟩⟩, ⟨.polynomial 69, [34, 85, 43, 4, 77], ⟨457, true, (46927/500000)⟩⟩]
def state53 : List Endpoint := [⟨457, true, (46927/500000)⟩, ⟨358, true, (122973/1000000)⟩, ⟨138, true, (155049/1000000)⟩, ⟨235, true, (213041/500000)⟩, ⟨389, true, (113329/1000000)⟩, ⟨458, true, (279813/1000000)⟩, ⟨349, true, (202643/500000)⟩, ⟨134, true, (605543/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨457, true, (46927/500000)⟩, ⟨358, true, (122973/1000000)⟩, ⟨138, true, (155049/1000000)⟩, ⟨235, true, (213041/500000)⟩, ⟨389, true, (113329/1000000)⟩, ⟨458, true, (279813/1000000)⟩, ⟨349, true, (202643/500000)⟩, ⟨134, true, (605543/1000000)⟩, ⟨345, true, (159633/500000)⟩, ⟨125, true, (169419/500000)⟩, ⟨234, true, (6879/15625)⟩, ⟨35, true, (112369/200000)⟩, ⟨34, true, (103259/200000)⟩, ⟨379, true, (12619/62500)⟩, ⟨137, true, (87723/250000)⟩, ⟨237, true, (15891/62500)⟩, ⟨37, true, (1903/6250)⟩, ⟨346, true, (443967/1000000)⟩, ⟨236, true, (188323/1000000)⟩, ⟨356, true, (302603/1000000)⟩, ⟨135, false, (21281/31250)⟩, ⟨145, false, (395303/1000000)⟩, ⟨123, true, (27459/62500)⟩, ⟨15, true, (125767/1000000)⟩, ⟨248, true, (104381/250000)⟩, ⟨45, true, (402423/1000000)⟩, ⟨25, true, (309459/1000000)⟩, ⟨47, true, (23763/200000)⟩, ⟨249, true, (190401/500000)⟩, ⟨149, true, (6641/50000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 33, 35, 39, 44, 46, 51, 58, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 59, [60, 6, 28, 57, 42], ⟨479, true, (6923/62500)⟩⟩, ⟨.polynomial 75, [27, 9, 26, 4, 47], ⟨245, true, (308347/1000000)⟩⟩, ⟨.polynomial 8, [10, 51, 57, 53, 23], ⟨359, true, (199723/1000000)⟩⟩, ⟨.polynomial 56, [25, 32, 33, 10, 41], ⟨139, true, (139817/500000)⟩⟩, ⟨.polynomial 10, [13, 58, 63, 59, 44], ⟨156, true, (61191/500000)⟩⟩, ⟨.polynomial 44, [12, 54, 1, 57, 25], ⟨149, true, (133411/1000000)⟩⟩, ⟨.polynomial 45, [54, 18, 59, 31, 7, 33, 49], ⟨357, true, (132873/1000000)⟩⟩, ⟨.polynomial 58, [14, 72, 61, 32, 24, 30, 53], ⟨146, true, (85327/500000)⟩⟩]
def state54 : List Endpoint := [⟨146, true, (85327/500000)⟩, ⟨357, true, (132873/1000000)⟩, ⟨149, true, (133411/1000000)⟩, ⟨156, true, (61191/500000)⟩, ⟨139, true, (139817/500000)⟩, ⟨359, true, (199723/1000000)⟩, ⟨245, true, (308347/1000000)⟩, ⟨479, true, (6923/62500)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 46, [18, 73, 16, 77, 11, 74, 47], ⟨36, true, (83359/500000)⟩⟩, ⟨.polynomial 15, [64, 67, 58, 27, 6, 68, 43], ⟨256, true, (30923/250000)⟩⟩, ⟨.polynomial 47, [71, 7, 4, 13, 40, 18, 30], ⟨249, true, (95849/250000)⟩⟩, ⟨.polynomial 16, [36, 65, 76, 18, 77, 66, 56], ⟨456, true, (21667/100000)⟩⟩, ⟨.polynomial 18, [10, 14, 17, 34, 36, 67, 47], ⟨258, true, (223557/500000)⟩⟩, ⟨.polynomial 21, [83, 13, 24, 73, 39, 70, 54], ⟨47, true, (29801/250000)⟩⟩, ⟨.polynomial 60, [69, 74, 23, 71, 36, 14, 55], ⟨147, true, (40507/250000)⟩⟩, ⟨.polynomial 23, [27, 63, 40, 68, 26, 65, 51], ⟨78, true, (292757/1000000)⟩⟩]
def state55 : List Endpoint := [⟨78, true, (292757/1000000)⟩, ⟨147, true, (40507/250000)⟩, ⟨47, true, (29801/250000)⟩, ⟨258, true, (223557/500000)⟩, ⟨456, true, (21667/100000)⟩, ⟨249, true, (95849/250000)⟩, ⟨256, true, (30923/250000)⟩, ⟨36, true, (83359/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 76, [26, 64, 14, 69, 19, 66, 52], ⟨278, true, (9291/40000)⟩⟩, ⟨.polynomial 25, [86, 82, 7], ⟨25, true, (77423/250000)⟩⟩, ⟨.polynomial 26, [34, 4, 75], ⟨34, true, (129171/250000)⟩⟩, ⟨.polynomial 63, [10, 84, 38], ⟨35, true, (562321/1000000)⟩⟩, ⟨.polynomial 27, [86, 85, 8], ⟨45, true, (40267/100000)⟩⟩, ⟨.polynomial 77, [81, 4, 71], ⟨248, true, (16731/40000)⟩⟩, ⟨.polynomial 78, [12, 81, 17], ⟨125, true, (169537/500000)⟩⟩, ⟨.polynomial 30, [80, 16, 23], ⟨345, true, (319727/1000000)⟩⟩]
def state56 : List Endpoint := [⟨345, true, (319727/1000000)⟩, ⟨125, true, (169537/500000)⟩, ⟨248, true, (16731/40000)⟩, ⟨45, true, (40267/100000)⟩, ⟨35, true, (562321/1000000)⟩, ⟨34, true, (129171/250000)⟩, ⟨25, true, (77423/250000)⟩, ⟨278, true, (9291/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 51, [81, 38, 9], ⟨134, true, (3787/6250)⟩⟩, ⟨.polynomial 31, [82, 38, 24], ⟨349, true, (50709/125000)⟩⟩, ⟨.polynomial 73, [26, 76, 74], ⟨458, true, (139927/500000)⟩⟩, ⟨.polynomial 32, [37], ⟨123, true, (6879/15625)⟩⟩, ⟨.polynomial 53, [3], ⟨145, false, (2463/6250)⟩⟩, ⟨.polynomial 33, [5], ⟨135, false, (680273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 88, 93, 99, 10, 33, 27], ⟨356, true, (7601/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [75, 19, 96, 97, 101, 41, 34], ⟨236, true, (47167/250000)⟩⟩]
def state57 : List Endpoint := [⟨236, true, (47167/250000)⟩, ⟨356, true, (7601/25000)⟩, ⟨135, false, (680273/1000000)⟩, ⟨145, false, (2463/6250)⟩, ⟨123, true, (6879/15625)⟩, ⟨458, true, (139927/500000)⟩, ⟨349, true, (50709/125000)⟩, ⟨134, true, (3787/6250)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨236, true, (47167/250000)⟩, ⟨356, true, (7601/25000)⟩, ⟨135, false, (680273/1000000)⟩, ⟨145, false, (2463/6250)⟩, ⟨123, true, (6879/15625)⟩, ⟨458, true, (139927/500000)⟩, ⟨349, true, (50709/125000)⟩, ⟨134, true, (3787/6250)⟩, ⟨125, true, (169537/500000)⟩, ⟨248, true, (16731/40000)⟩, ⟨45, true, (40267/100000)⟩, ⟨35, true, (562321/1000000)⟩, ⟨34, true, (129171/250000)⟩, ⟨25, true, (77423/250000)⟩, ⟨78, true, (292757/1000000)⟩, ⟨147, true, (40507/250000)⟩, ⟨47, true, (29801/250000)⟩, ⟨258, true, (223557/500000)⟩, ⟨249, true, (95849/250000)⟩, ⟨256, true, (30923/250000)⟩, ⟨36, true, (83359/500000)⟩, ⟨146, true, (85327/500000)⟩, ⟨357, true, (132873/1000000)⟩, ⟨149, true, (133411/1000000)⟩, ⟨359, true, (199723/1000000)⟩, ⟨138, true, (155049/1000000)⟩, ⟨235, true, (213041/500000)⟩, ⟨389, true, (113329/1000000)⟩, ⟨234, true, (6879/15625)⟩, ⟨237, true, (15891/62500)⟩, ⟨129, true, (308391/1000000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨237, false, (47399/100000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 29, 34, 35, 36, 42, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 102] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 4,5, false⟩, [43, 49, 14, 16, 10, 5], ⟨457, true, (23509/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [43, 57, 60, 30, 67, 21, 64], ⟨67, true, (103387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [44, 58, 61, 31, 6, 37], ⟨137, false, (283721/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [45, 59, 62, 32, 21, 9], ⟨479, true, (27797/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [44, 57, 62, 4, 12, 58], ⟨156, true, (7651/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [42, 36, 62, 63, 33, 12, 11], ⟨346, true, (223149/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [43, 37, 63, 64, 65, 21, 2], ⟨467, true, (107417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [43, 6, 29, 63, 60, 28, 2], ⟨167, true, (60377/500000)⟩⟩]
def state58 : List Endpoint := [⟨167, true, (60377/500000)⟩, ⟨467, true, (107417/1000000)⟩, ⟨346, true, (223149/500000)⟩, ⟨156, true, (7651/62500)⟩, ⟨479, true, (27797/250000)⟩, ⟨137, false, (283721/500000)⟩, ⟨67, true, (103387/1000000)⟩, ⟨457, true, (23509/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [41, 55, 57, 7, 20, 19, 72], ⟨37, true, (305429/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [42, 56, 58, 8, 37, 35, 69], ⟨237, true, (254839/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [43, 57, 59, 9, 17, 64, 35], ⟨137, true, (175709/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [44, 58, 60, 10, 17, 35, 38], ⟨379, true, (203423/1000000)⟩⟩, ⟨.polynomial 34, [3, 28, 68], ⟨34, true, (517633/1000000)⟩⟩, ⟨.polynomial 65, [33, 75, 14], ⟨35, true, (281879/500000)⟩⟩, ⟨.polynomial 35, [75, 12, 6], ⟨17, true, (317141/1000000)⟩⟩, ⟨.polynomial 0, [5, 74, 71], ⟨234, true, (440839/1000000)⟩⟩]
def state59 : List Endpoint := [⟨234, true, (440839/1000000)⟩, ⟨17, true, (317141/1000000)⟩, ⟨35, true, (281879/500000)⟩, ⟨34, true, (517633/1000000)⟩, ⟨379, true, (203423/1000000)⟩, ⟨137, true, (175709/500000)⟩, ⟨237, true, (254839/1000000)⟩, ⟨37, true, (305429/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 79, [35, 74, 11], ⟨125, true, (84777/250000)⟩⟩, ⟨.polynomial 67, [73, 39, 16], ⟨345, true, (319909/1000000)⟩⟩, ⟨.polynomial 38, [74, 7, 33], ⟨134, true, (303223/500000)⟩⟩, ⟨.polynomial 40, [75, 7, 15], ⟨349, true, (407611/1000000)⟩⟩, ⟨.polynomial 68, [19, 69, 67], ⟨458, true, (70009/250000)⟩⟩, ⟨.polynomial 80, [88, 31, 34, 8, 67], ⟨24, true, (11281/50000)⟩⟩, ⟨.polynomial 81, [89, 39, 35, 82, 63], ⟨28, true, (93471/1000000)⟩⟩, ⟨.polynomial 3, [7, 77, 27, 5, 58], ⟨235, true, (427089/1000000)⟩⟩]
def state60 : List Endpoint := [⟨235, true, (427089/1000000)⟩, ⟨28, true, (93471/1000000)⟩, ⟨24, true, (11281/50000)⟩, ⟨458, true, (70009/250000)⟩, ⟨349, true, (407611/1000000)⟩, ⟨134, true, (303223/500000)⟩, ⟨345, true, (319909/1000000)⟩, ⟨125, true, (84777/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 41, [28, 76, 84, 13, 56], ⟨138, true, (155331/1000000)⟩⟩, ⟨.polynomial 43, [79, 77, 47, 0, 22], ⟨358, true, (61591/500000)⟩⟩, ⟨.polynomial 69, [36, 75, 42, 5, 69], ⟨457, true, (5879/62500)⟩⟩, ⟨.polynomial 59, [86, 7, 45, 83, 69], ⟨479, true, (111461/1000000)⟩⟩, ⟨.polynomial 75, [41, 10, 38, 4, 74], ⟨245, true, (154621/500000)⟩⟩, ⟨.polynomial 8, [11, 77, 83, 79, 32], ⟨359, true, (100247/500000)⟩⟩, ⟨.polynomial 56, [34, 53, 60, 11, 68], ⟨139, true, (140193/500000)⟩⟩, ⟨.polynomial 44, [12, 79, 0, 82, 33], ⟨149, true, (33453/250000)⟩⟩]
def state61 : List Endpoint := [⟨149, true, (33453/250000)⟩, ⟨139, true, (140193/500000)⟩, ⟨359, true, (100247/500000)⟩, ⟨245, true, (154621/500000)⟩, ⟨479, true, (111461/1000000)⟩, ⟨457, true, (5879/62500)⟩, ⟨358, true, (61591/500000)⟩, ⟨138, true, (155331/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨149, true, (33453/250000)⟩, ⟨359, true, (100247/500000)⟩, ⟨245, true, (154621/500000)⟩, ⟨479, true, (111461/1000000)⟩, ⟨457, true, (5879/62500)⟩, ⟨358, true, (61591/500000)⟩, ⟨138, true, (155331/1000000)⟩, ⟨235, true, (427089/1000000)⟩, ⟨28, true, (93471/1000000)⟩, ⟨24, true, (11281/50000)⟩, ⟨458, true, (70009/250000)⟩, ⟨134, true, (303223/500000)⟩, ⟨345, true, (319909/1000000)⟩, ⟨125, true, (84777/250000)⟩, ⟨234, true, (440839/1000000)⟩, ⟨17, true, (317141/1000000)⟩, ⟨35, true, (281879/500000)⟩, ⟨34, true, (517633/1000000)⟩, ⟨379, true, (203423/1000000)⟩, ⟨137, true, (175709/500000)⟩, ⟨237, true, (254839/1000000)⟩, ⟨467, true, (107417/1000000)⟩, ⟨346, true, (223149/500000)⟩, ⟨236, true, (47167/250000)⟩, ⟨356, true, (7601/25000)⟩, ⟨123, true, (6879/15625)⟩, ⟨248, true, (16731/40000)⟩, ⟨45, true, (40267/100000)⟩, ⟨25, true, (77423/250000)⟩, ⟨47, true, (29801/250000)⟩, ⟨258, true, (223557/500000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 32, 33, 36, 41, 42, 45, 48, 49, 62, 63, 65, 66, 68, 69, 71, 73, 74, 75, 76, 77, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 45, [43, 17, 46, 27, 5, 29, 40], ⟨357, true, (26633/200000)⟩⟩, ⟨.polynomial 46, [15, 57, 13, 60, 8, 58, 38], ⟨36, true, (20879/125000)⟩⟩, ⟨.polynomial 82, [12, 61, 32, 59, 28, 58, 39], ⟨68, true, (40267/250000)⟩⟩, ⟨.polynomial 15, [51, 54, 47, 26, 4, 55, 37], ⟨256, true, (61921/500000)⟩⟩, ⟨.polynomial 16, [31, 51, 60, 15, 61, 52, 46], ⟨456, true, (3388/15625)⟩⟩, ⟨.polynomial 21, [65, 9, 21, 58, 33, 55, 43], ⟨47, true, (23899/200000)⟩⟩, ⟨.polynomial 60, [54, 59, 19, 56, 31, 10, 44], ⟨147, true, (81149/500000)⟩⟩, ⟨.polynomial 23, [24, 50, 34, 53, 23, 52, 42], ⟨78, true, (293449/1000000)⟩⟩]
def state62 : List Endpoint := [⟨78, true, (293449/1000000)⟩, ⟨147, true, (81149/500000)⟩, ⟨47, true, (23899/200000)⟩, ⟨456, true, (3388/15625)⟩, ⟨256, true, (61921/500000)⟩, ⟨68, true, (40267/250000)⟩, ⟨36, true, (20879/125000)⟩, ⟨357, true, (26633/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 76, [22, 51, 10, 54, 15, 53, 43], ⟨278, true, (116383/500000)⟩⟩, ⟨.polynomial 83, [4, 55, 33, 54, 31, 52, 44], ⟨678, true, (95621/500000)⟩⟩, ⟨.polynomial 25, [69, 66, 6], ⟨25, true, (154921/500000)⟩⟩, ⟨.polynomial 84, [9, 66, 58], ⟨13, true, (44129/125000)⟩⟩, ⟨.polynomial 27, [69, 68, 7], ⟨45, true, (25177/62500)⟩⟩, ⟨.polynomial 85, [7, 5, 58], ⟨48, true, (63243/125000)⟩⟩, ⟨.polynomial 77, [67, 5, 59], ⟨248, true, (209383/500000)⟩⟩, ⟨.polynomial 30, [65, 14, 19], ⟨345, true, (320229/1000000)⟩⟩]
def state63 : List Endpoint := [⟨345, true, (320229/1000000)⟩, ⟨248, true, (209383/500000)⟩, ⟨48, true, (63243/125000)⟩, ⟨45, true, (25177/62500)⟩, ⟨13, true, (44129/125000)⟩, ⟨25, true, (154921/500000)⟩, ⟨678, true, (95621/500000)⟩, ⟨278, true, (116383/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 51, [66, 35, 9], ⟨134, true, (151679/250000)⟩⟩, ⟨.polynomial 31, [67, 35, 20], ⟨349, true, (101971/250000)⟩⟩, ⟨.polynomial 73, [22, 63, 61], ⟨458, true, (4376/15625)⟩⟩, ⟨.polynomial 86, [40, 64, 9], ⟨468, true, (391659/1000000)⟩⟩, ⟨.polynomial 32, [34], ⟨123, true, (440839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,5, false⟩, [61, 66, 13, 15, 8, 2], ⟨457, true, (94197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [61, 72, 75, 42, 81, 20, 79], ⟨67, true, (103431/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 55, 74, 75, 37, 6, 5], ⟨346, true, (223961/500000)⟩⟩]
def state64 : List Endpoint := [⟨346, true, (223961/500000)⟩, ⟨67, true, (103431/1000000)⟩, ⟨457, true, (94197/1000000)⟩, ⟨123, true, (440839/1000000)⟩, ⟨468, true, (391659/1000000)⟩, ⟨458, true, (4376/15625)⟩, ⟨349, true, (101971/250000)⟩, ⟨134, true, (151679/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨346, true, (223961/500000)⟩, ⟨67, true, (103431/1000000)⟩, ⟨457, true, (94197/1000000)⟩, ⟨123, true, (440839/1000000)⟩, ⟨468, true, (391659/1000000)⟩, ⟨458, true, (4376/15625)⟩, ⟨134, true, (151679/250000)⟩, ⟨345, true, (320229/1000000)⟩, ⟨248, true, (209383/500000)⟩, ⟨48, true, (63243/125000)⟩, ⟨13, true, (44129/125000)⟩, ⟨25, true, (154921/500000)⟩, ⟨78, true, (293449/1000000)⟩, ⟨256, true, (61921/500000)⟩, ⟨68, true, (40267/250000)⟩, ⟨357, true, (26633/200000)⟩, ⟨149, true, (33453/250000)⟩, ⟨359, true, (100247/500000)⟩, ⟨138, true, (155331/1000000)⟩, ⟨235, true, (427089/1000000)⟩, ⟨28, true, (93471/1000000)⟩, ⟨24, true, (11281/50000)⟩, ⟨234, true, (440839/1000000)⟩, ⟨17, true, (317141/1000000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨458, false, (49064331/125500000)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 16, 20, 21, 23, 24, 25, 30, 31, 32, 33, 38, 39, 55, 57, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 84] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [25, 27, 29, 2, 21, 11, 20], ⟨27, true, (176377/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,3, false⟩, [26, 28, 30, 3, 23, 20, 38], ⟨237, true, (127609/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [27, 29, 31, 4, 8, 33, 20], ⟨137, true, (70351/200000)⟩⟩]
def state65 : List Endpoint := [⟨137, true, (70351/200000)⟩, ⟨237, true, (127609/500000)⟩, ⟨27, true, (176377/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-44129/125000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-63243/125000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-440839/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-440839/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-209383/500000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-308391/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((679771/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-100247/500000),[])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((11249/15625),[]), (1,[3, 10])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-33453/250000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-391659/1000000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-40267/250000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-127609/500000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-317141/1000000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-70351/200000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-293449/1000000),[])]
def factor21 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-223961/500000),[])]
def factor22 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-103431/1000000),[])]
def factor23 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-61921/500000),[])]
def factor25 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-26633/200000),[])]
def factor28 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]),(-1,[3])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,2,9,1) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation39
def terms : SignedPoly := earSupportTerms (5,0,2,7,4) true (41049649/25000000)
end CoordinateRelation39
def factor39 : Polynomial := [((-246137068388491/251000000000000),[4, 9]), ((246137068388491/251000000000000),[3, 4]), ((-166001407571509/251000000000000),[9]), ((246137068388491/251000000000000),[8]), ((-246137068388491/251000000000000),[]), ((166001407571509/251000000000000),[3, 8]), ((41049649/25000000),[0]), ((-41049649/25000000),[0, 8])]
def factor40 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor42 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (44129/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((44129/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (63243/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((63243/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (440839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((440839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (440839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((440839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (209383/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((209383/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (308391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((308391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨345, true, (320229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((320229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (100247/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((100247/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (4376/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((4376/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (33453/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((33453/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨468, true, (391659/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((391659/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (40267/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((40267/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (127609/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((127609/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (317141/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((317141/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (70351/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((70351/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (293449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((293449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (223961/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((223961/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (103431/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((103431/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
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
  · have he := hb (⟨256, true, (61921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((61921/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (26633/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((26633/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation38.terms (by simpa [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 0 2 7 4 true (2783/5000) (4199/10000) (3049/10000) (41049649/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (2783/5000) (154921/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨25, true, (154921/500000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,7) true (4199/10000) (176377/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (176377/1000000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨247, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    have hU := hb (⟨45, false, (166001407571509/251000000000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,5)) ≤ (((166001407571509/251000000000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,5,7)) :=
      Bracket.read_sound (b := (4,5,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,5,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((75339/500000),(9641/31250)), ((93887/500000),(74053/250000)), ((629449/1000000),(15363/20000)), ((629449/1000000),(132659/200000)), ((629449/1000000),(132659/200000)), ((629449/1000000),(768099/1000000)), ((39617/250000),(315573/1000000)), ((292493/1000000),(535561/1000000)), ((742773/1000000),(862599/1000000)), ((208477/500000),(584507/1000000)), ((904603/1000000),1), ((31/251),(157351/1000000)), ((131131/500000),(206159/500000)), ((88957/100000),1)]

def box0 : Box := [((31/251),(473717/1000000)), ((31/251),(373537/1000000)), ((626463/1000000),(220/251)), ((629449/1000000),(220/251)), ((529671/1000000),(220/251)), ((146363/250000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((144957/200000),1), ((31/251),(370551/1000000)), ((131131/500000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(473717/1000000)⟩, ⟨1,3,true,(629449/1000000)⟩, ⟨1,11,false,(370551/1000000)⟩, ⟨2,1,false,(373537/1000000)⟩, ⟨2,2,true,(626463/1000000)⟩, ⟨3,5,true,(146363/250000)⟩, ⟨4,10,true,(144957/200000)⟩, ⟨5,12,true,(131131/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(473717/1000000)), ((31/251),(373537/1000000)), ((626463/1000000),(220/251)), ((629449/1000000),(220/251)), ((529671/1000000),(132659/200000)), ((146363/250000),(768099/1000000)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((392601/500000),1), ((31/251),(67487/200000)), ((131131/500000),(87791/200000)), ((365401/500000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(392601/500000)⟩, ⟨7,4,false,(711153/1000000)⟩, ⟨8,12,false,(559923/1000000)⟩, ⟨9,4,false,(132659/200000)⟩, ⟨9,11,false,(67487/200000)⟩, ⟨10,13,true,(365401/500000)⟩, ⟨11,5,false,(768099/1000000)⟩, ⟨11,12,false,(87791/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(40627/100000)), ((31/251),(373537/1000000)), ((626463/1000000),(220/251)), ((629449/1000000),(220/251)), ((529671/1000000),(132659/200000)), ((146363/250000),(768099/1000000)), ((144277/1000000),(90223/200000)), ((284573/1000000),(535561/1000000)), ((413201/1000000),(220/251)), ((16947/50000),(161721/250000)), ((392601/500000),1), ((31/251),(67487/200000)), ((131131/500000),(87791/200000)), ((88957/100000),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(88957/100000)⟩, ⟨12,6,false,(479861/1000000)⟩, ⟨13,6,true,(144277/1000000)⟩, ⟨14,6,false,(90223/200000)⟩, ⟨14,7,false,(535561/1000000)⟩, ⟨15,7,true,(284573/1000000)⟩, ⟨16,9,true,(16947/50000)⟩, ⟨17,0,false,(40627/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(40627/100000)), ((31/251),(373537/1000000)), ((626463/1000000),(220/251)), ((629449/1000000),(220/251)), ((529671/1000000),(132659/200000)), ((146363/250000),(768099/1000000)), ((144277/1000000),(220461/500000)), ((292493/1000000),(535561/1000000)), ((161641/250000),(862599/1000000)), ((208477/500000),(632989/1000000)), ((392601/500000),1), ((31/251),(67487/200000)), ((131131/500000),(87791/200000)), ((88957/100000),1)]
def cutGroup3 : List Cut := [⟨17,8,true,(492001/1000000)⟩, ⟨18,8,true,(101771/200000)⟩, ⟨19,8,false,(862599/1000000)⟩, ⟨20,9,true,(208477/500000)⟩, ⟨21,6,false,(220461/500000)⟩, ⟨22,7,true,(292493/1000000)⟩, ⟨23,8,true,(161641/250000)⟩, ⟨23,9,false,(632989/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(40627/100000)), ((31/251),(373537/1000000)), ((626463/1000000),(855723/1000000)), ((629449/1000000),(768099/1000000)), ((529671/1000000),(132659/200000)), ((629449/1000000),(768099/1000000)), ((39617/250000),(315573/1000000)), ((292493/1000000),(535561/1000000)), ((742773/1000000),(862599/1000000)), ((208477/500000),(632989/1000000)), ((392601/500000),1), ((31/251),(67487/200000)), ((131131/500000),(87791/200000)), ((88957/100000),1)]
def cutGroup4 : List Cut := [⟨24,6,false,(404879/1000000)⟩, ⟨25,6,true,(39617/250000)⟩, ⟨26,6,false,(315573/1000000)⟩, ⟨27,8,true,(698359/1000000)⟩, ⟨28,8,true,(742773/1000000)⟩, ⟨29,3,false,(768099/1000000)⟩, ⟨29,5,true,(629449/1000000)⟩, ⟨30,2,false,(855723/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(40627/100000)), ((150941/1000000),(74053/250000)), ((626463/1000000),(15363/20000)), ((629449/1000000),(132659/200000)), ((629449/1000000),(132659/200000)), ((629449/1000000),(768099/1000000)), ((39617/250000),(315573/1000000)), ((292493/1000000),(535561/1000000)), ((742773/1000000),(862599/1000000)), ((208477/500000),(632989/1000000)), ((854729/1000000),1), ((31/251),(67487/200000)), ((131131/500000),(206159/500000)), ((88957/100000),1)]
def cutGroup5 : List Cut := [⟨31,12,false,(206159/500000)⟩, ⟨32,1,true,(144277/1000000)⟩, ⟨33,3,false,(132659/200000)⟩, ⟨33,4,true,(629449/1000000)⟩, ⟨34,1,true,(150941/1000000)⟩, ⟨35,1,false,(74053/250000)⟩, ⟨35,10,true,(854729/1000000)⟩, ⟨36,2,false,(15363/20000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨37,11,false,(83167/250000)⟩, ⟨38,2,true,(629449/1000000)⟩, ⟨39,9,false,(584507/1000000)⟩, ⟨40,0,true,(75339/500000)⟩, ⟨41,1,true,(93887/500000)⟩, ⟨0,0,false,(9641/31250)⟩, ⟨1,10,true,(904603/1000000)⟩, ⟨1,11,false,(157351/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor42.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor42 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  exact coordinate_false p hbox hs hstate65


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmmm
