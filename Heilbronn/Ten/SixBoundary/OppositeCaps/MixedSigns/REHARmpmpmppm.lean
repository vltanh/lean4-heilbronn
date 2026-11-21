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

/-! The scalar contradiction of the HA/RE route Rmpmpmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmppm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (5,7,2) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (470329/1000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,3)]), (1,[(2,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (-1,[36, 239]), (1,[39, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,6,7,9⟩
def clause : Clause := [[(-1,[236, 379]), (1,[237, 369]), (-1,[239, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (1,[347, 139]), (-1,[349, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,6,8⟩
def clause : Clause := [[(-1,[24, 468]), (-1,[46, 248]), (1,[48, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,2,3,6⟩
def clause : Clause := [[(-1,[27, 367]), (1,[37, 267]), (-1,[67, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (-1,[67, 378]), (1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (-1,[267, 378]), (1,[278, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (1,[367, 478]), (-1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,3,1⟩
def clause : Clause := [[(-1,[29, 139]), (1,[39, 129]), (-1,[19, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,3,6⟩
def clause : Clause := [[(-1,[29, 369]), (-1,[39, 269]), (1,[69, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [[(1,[236, 49]), (-1,[369, 24]), (-1,[269, 34]), (-1,[239, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 2 3 4 9
def clause : Clause := [[(-1,[234, 59]), (-1,[349, 25]), (1,[249, 35]), (-1,[239, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 2 3 8 9
def clause : Clause := [[(-1,[238, 79]), (-1,[389, 27]), (1,[289, 37]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 3 0 7 8 9
def clause : Clause := [[(-1,[78, 239]), (-1,[789, 23]), (1,[89, 237]), (-1,[79, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (-1,[689, 247]), (1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(1,[36, 279]), (-1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (-1,[678, 29]), (-1,[78, 269]), (1,[68, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (1,[246, 39]), (-1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (-1,[247, 39]), (1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(-1,[26, 389]), (1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (1,[147, 239]), (-1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 9 2 6 7 8
def clause : Clause := [[(-1,[267, 389]), (-1,[678, 239]), (1,[278, 369]), (-1,[268, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 7 0 2 3 9
def clause : Clause := [[(-1,[23, 679]), (-1,[239, 67]), (1,[39, 267]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 7 2 3 8 9
def clause : Clause := [[(-1,[238, 679]), (-1,[389, 267]), (1,[289, 367]), (-1,[239, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (1,[267]), (-1,[247]), (1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportQuad (9,3,2,0) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (9,5,4,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(1,[24, 267]), (-1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(-1,[26, 367]), (1,[36, 267]), (-1,[67, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(-1,[26, 369]), (-1,[36, 269]), (1,[69, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,3,7,8⟩
def clause : Clause := [[(-1,[236, 678]), (-1,[267, 368]), (1,[268, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,2,4,6⟩
def clause : Clause := [[(-1,[27, 467]), (1,[47, 267]), (-1,[67, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(1,[367, 789]), (-1,[378, 679]), (-1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(-1,[236, 47]), (-1,[367, 24]), (1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [[(1,[367, 48]), (-1,[678, 34]), (-1,[378, 46]), (-1,[368, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 6 2 3 4 5
def clause : Clause := [[(-1,[234, 56]), (-1,[345, 26]), (1,[245, 36]), (-1,[235, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 7 2 3 6 9
def clause : Clause := [[(1,[236, 79]), (-1,[369, 27]), (-1,[269, 37]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (-1,[589, 47]), (1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (-1,[256, 48]), (1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [[(-1,[246, 78]), (-1,[467, 28]), (1,[267, 48]), (-1,[247, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 3 0 6 8 9
def clause : Clause := [[(-1,[68, 239]), (-1,[689, 23]), (1,[89, 236]), (-1,[69, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 3 6 7 8 9
def clause : Clause := [[(-1,[678, 239]), (-1,[789, 236]), (1,[689, 237]), (-1,[679, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 4 3 6 7 8
def clause : Clause := [[(1,[367, 248]), (-1,[678, 234]), (-1,[378, 246]), (-1,[368, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (1,[589, 246]), (-1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 7 0 4 6 8
def clause : Clause := [[(-1,[46, 278]), (-1,[468, 27]), (-1,[68, 247]), (1,[48, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 7 4 5 8 9
def clause : Clause := [[(-1,[458, 279]), (-1,[589, 247]), (1,[489, 257]), (-1,[459, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 3 7 0 4 8 9
def clause : Clause := [[(-1,[48, 379]), (-1,[489, 37]), (1,[89, 347]), (-1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (1,[267]), (-1,[257]), (1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 2) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (9,3,2,0) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,7,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 33], ⟨267, false, (153139/1000000)⟩⟩, ⟨.polynomial 0, [9, 49], ⟨367, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [10, 49, 34], ⟨236, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [11, 62, 50], ⟨369, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [12, 62, 34], ⟨279, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [84, 70, 82, 76, 25], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [85, 69, 82, 76, 25], ⟨29, true, (110897/1000000)⟩⟩, ⟨.polynomial 5, [80, 74, 79, 75, 24], ⟨36, true, (145209/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (145209/1000000)⟩, ⟨29, true, (110897/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨279, false, (566989/1000000)⟩, ⟨369, false, (566989/1000000)⟩, ⟨236, false, (380989/1000000)⟩, ⟨367, false, (153139/1000000)⟩, ⟨267, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [87, 45, 80, 65, 18], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [88, 41, 1, 65, 27], ⟨236, true, (7549/50000)⟩⟩, ⟨.polynomial 8, [67, 50, 66, 51, 21], ⟨389, true, (132469/1000000)⟩⟩, ⟨.polynomial 9, [1, 41, 67, 44, 7], ⟨237, true, (138597/1000000)⟩⟩, ⟨.polynomial 10, [55, 42, 52, 47, 13], ⟨347, true, (104559/1000000)⟩⟩, ⟨.polynomial 11, [91, 39, 81, 66, 28], ⟨246, true, (98807/1000000)⟩⟩, ⟨.polynomial 12, [79, 42, 78, 43, 31], ⟨589, true, (110667/1000000)⟩⟩, ⟨.polynomial 13, [59, 40, 54, 43, 15], ⟨359, true, (25831/200000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (25831/200000)⟩, ⟨589, true, (110667/1000000)⟩, ⟨246, true, (98807/1000000)⟩, ⟨347, true, (104559/1000000)⟩, ⟨237, true, (138597/1000000)⟩, ⟨389, true, (132469/1000000)⟩, ⟨236, true, (7549/50000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [91, 39, 78, 66, 15], ⟨16, true, (28239/250000)⟩⟩, ⟨.polynomial 15, [91, 50, 79, 5, 16], ⟨37, true, (70323/500000)⟩⟩, ⟨.polynomial 16, [0, 40, 80, 49, 16], ⟨78, true, (141891/1000000)⟩⟩, ⟨.polynomial 17, [7, 41, 67, 50, 17], ⟨278, true, (70323/500000)⟩⟩, ⟨.polynomial 18, [7, 42, 51, 47, 18], ⟨478, true, (4799/40000)⟩⟩, ⟨.polynomial 19, [12, 50, 86, 62, 36], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 20, [15, 56, 85, 78, 40], ⟨129, true, (711/6250)⟩⟩, ⟨.polynomial 21, [16, 55, 93, 70, 31], ⟨69, true, (31701/250000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (31701/250000)⟩, ⟨129, true, (711/6250)⟩, ⟨358, true, (97719/1000000)⟩, ⟨478, true, (4799/40000)⟩, ⟨278, true, (70323/500000)⟩, ⟨78, true, (141891/1000000)⟩, ⟨37, true, (70323/500000)⟩, ⟨16, true, (28239/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [94, 49, 87, 8, 25], ⟨59, true, (55473/500000)⟩⟩, ⟨.polynomial 23, [81, 53, 76, 65, 30], ⟨359, true, (15197/100000)⟩⟩, ⟨.polynomial 24, [72, 15, 71, 56, 34], ⟨789, true, (134797/1000000)⟩⟩, ⟨.polynomial 25, [59, 105, 74, 100, 83, 95, 24], ⟨49, true, (23703/62500)⟩⟩, ⟨.polynomial 26, [88, 3, 68, 105, 84, 97, 48], ⟨249, true, (334559/1000000)⟩⟩, ⟨.polynomial 27, [86, 90, 18, 103, 85, 10, 31], ⟨37, true, (78003/500000)⟩⟩, ⟨.polynomial 28, [54, 21, 60, 95, 4, 11, 42], ⟨357, true, (108551/1000000)⟩⟩, ⟨.polynomial 29, [74, 7, 67, 3, 73, 94, 49], ⟨146, true, (152957/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (152957/1000000)⟩, ⟨357, true, (108551/1000000)⟩, ⟨37, true, (78003/500000)⟩, ⟨249, true, (334559/1000000)⟩, ⟨49, true, (23703/62500)⟩, ⟨789, true, (134797/1000000)⟩, ⟨359, true, (15197/100000)⟩, ⟨59, true, (55473/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [13, 88, 5, 111, 93, 89, 44], ⟨237, true, (156253/1000000)⟩⟩, ⟨.polynomial 31, [55, 4, 6, 19, 54, 87, 39], ⟨679, true, (106637/1000000)⟩⟩, ⟨.polynomial 32, [103, 14, 63, 108, 99, 88, 49], ⟨257, true, (149313/1000000)⟩⟩, ⟨.polynomial 33, [68, 28, 97, 91, 5, 82, 30], ⟨36, true, (157611/1000000)⟩⟩, ⟨.polynomial 34, [98, 81, 58, 29, 17, 83, 31], ⟨68, true, (4853/31250)⟩⟩, ⟨.polynomial 35, [76, 84, 73, 88, 75, 14, 45], ⟨156, true, (35507/250000)⟩⟩, ⟨.polynomial 36, [107, 74, 105, 81, 106, 77, 57], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 37, [107, 73, 15, 82, 11, 75, 58], ⟨469, true, (4863/25000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (4863/25000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨156, true, (35507/250000)⟩, ⟨68, true, (4853/31250)⟩, ⟨36, true, (157611/1000000)⟩, ⟨257, true, (149313/1000000)⟩, ⟨679, true, (106637/1000000)⟩, ⟨237, true, (156253/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨469, true, (4863/25000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨156, true, (35507/250000)⟩, ⟨68, true, (4853/31250)⟩, ⟨36, true, (157611/1000000)⟩, ⟨257, true, (149313/1000000)⟩, ⟨679, true, (106637/1000000)⟩, ⟨237, true, (156253/1000000)⟩, ⟨146, true, (152957/1000000)⟩, ⟨357, true, (108551/1000000)⟩, ⟨37, true, (78003/500000)⟩, ⟨789, true, (134797/1000000)⟩, ⟨359, true, (15197/100000)⟩, ⟨69, true, (31701/250000)⟩, ⟨129, true, (711/6250)⟩, ⟨358, true, (97719/1000000)⟩, ⟨478, true, (4799/40000)⟩, ⟨16, true, (28239/250000)⟩, ⟨589, true, (110667/1000000)⟩, ⟨347, true, (104559/1000000)⟩, ⟨389, true, (132469/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨29, true, (110897/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨369, false, (566989/1000000)⟩, ⟨267, false, (153139/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18, 19, 23, 25, 27, 29, 31, 33, 34, 36, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 102, 105, 106, 107, 108, 110, 112, 114, 115, 116, 117, 118, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [74, 54, 71, 56, 73, 55, 43], ⟨567, true, (25411/200000)⟩⟩, ⟨.polynomial 39, [67, 54, 62, 57, 66, 56, 34], ⟨569, true, (30653/200000)⟩⟩, ⟨.polynomial 40, [84, 53, 77, 71, 81, 59, 44], ⟨246, true, (161893/1000000)⟩⟩, ⟨.polynomial 41, [85, 52, 70, 79, 81, 60, 35], ⟨47, true, (68779/500000)⟩⟩, ⟨.polynomial 42, [83, 24, 7, 73, 27, 55, 46], ⟨268, true, (177401/1000000)⟩⟩, ⟨.polynomial 43, [76, 25, 50, 81, 8, 54, 29], ⟨78, true, (161033/1000000)⟩⟩, ⟨.polynomial 44, [74, 55, 69, 63, 73, 59, 38], ⟨147, true, (9553/50000)⟩⟩, ⟨.polynomial 45, [69, 27, 52, 76, 2, 56, 31], ⟨278, true, (164659/1000000)⟩⟩]
def state5 : List Endpoint := [⟨278, true, (164659/1000000)⟩, ⟨147, true, (9553/50000)⟩, ⟨78, true, (161033/1000000)⟩, ⟨268, true, (177401/1000000)⟩, ⟨47, true, (68779/500000)⟩, ⟨246, true, (161893/1000000)⟩, ⟨569, true, (30653/200000)⟩, ⟨567, true, (25411/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [91, 14, 77, 79, 30, 60, 50], ⟨267, true, (101/1000)⟩⟩, ⟨.polynomial 47, [79, 15, 29, 0, 78, 54, 35], ⟨367, true, (20043/200000)⟩⟩, ⟨.polynomial 48, [85, 84, 11], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 49, [7, 5, 27], ⟨48, true, (209283/500000)⟩⟩, ⟨.polynomial 50, [86, 83, 11], ⟨57, true, (62611/200000)⟩⟩, ⟨.polynomial 51, [84, 26, 19], ⟨79, true, (326441/1000000)⟩⟩, ⟨.polynomial 52, [17, 27, 50], ⟨689, false, (118879/200000)⟩⟩, ⟨.polynomial 53, [9, 51, 26], ⟨79, false, (116133/200000)⟩⟩]
def state6 : List Endpoint := [⟨79, false, (116133/200000)⟩, ⟨689, false, (118879/200000)⟩, ⟨79, true, (326441/1000000)⟩, ⟨57, true, (62611/200000)⟩, ⟨48, true, (209283/500000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨367, true, (20043/200000)⟩, ⟨267, true, (101/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [23, 48, 65], ⟨279, false, (62967/125000)⟩⟩, ⟨.polynomial 55, [14, 84, 42], ⟨467, true, (50877/500000)⟩⟩, ⟨.polynomial 56, [15, 79, 18], ⟨249, true, (449413/1000000)⟩⟩, ⟨.polynomial 57, [86, 11, 35], ⟨248, true, (188817/500000)⟩⟩, ⟨.polynomial 58, [86, 81, 18], ⟨259, true, (67853/200000)⟩⟩, ⟨.polynomial 59, [85, 12, 67], ⟨127, true, (287/1000)⟩⟩, ⟨.polynomial 60, [13, 83, 28], ⟨279, true, (300637/1000000)⟩⟩, ⟨.polynomial 61, [42, 13, 5], ⟨346, true, (9579/31250)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (9579/31250)⟩, ⟨279, true, (300637/1000000)⟩, ⟨127, true, (287/1000)⟩, ⟨259, true, (67853/200000)⟩, ⟨248, true, (188817/500000)⟩, ⟨249, true, (449413/1000000)⟩, ⟨467, true, (50877/500000)⟩, ⟨279, false, (62967/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [33, 14, 23], ⟨356, true, (335821/1000000)⟩⟩, ⟨.polynomial 63, [15, 74, 31], ⟨369, true, (74963/250000)⟩⟩, ⟨.polynomial 64, [8, 42, 71], ⟨468, true, (314729/1000000)⟩⟩, ⟨.polynomial 65, [72, 33, 38], ⟨689, true, (167217/500000)⟩⟩, ⟨.polynomial 66, [104, 60], ⟨29, true, (5571/50000)⟩⟩, ⟨.polynomial 67, [8, 12], ⟨579, true, (172207/1000000)⟩⟩, ⟨.polynomial 68, [3, 15], ⟨489, true, (131861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [73, 5, 44, 35, 20, 90, 78], ⟨456, true, (99103/500000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (99103/500000)⟩, ⟨489, true, (131861/1000000)⟩, ⟨579, true, (172207/1000000)⟩, ⟨29, true, (5571/50000)⟩, ⟨689, true, (167217/500000)⟩, ⟨468, true, (314729/1000000)⟩, ⟨369, true, (74963/250000)⟩, ⟨356, true, (335821/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [74, 81, 18, 42, 104, 47, 50], ⟨578, true, (33239/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [74, 1, 107, 108, 21, 105], ⟨68, true, (4889/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [75, 2, 108, 109, 71, 82], ⟨568, false, (616913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [75, 43, 52, 110, 113, 102, 13], ⟨267, true, (731/6250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [74, 36, 49, 111, 59, 16, 96], ⟨268, true, (211833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [74, 4, 31, 24, 74], ⟨57, false, (549267/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [75, 5, 32, 25, 74, 56], ⟨789, false, (191037/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [23, 45, 52, 110, 122, 46, 108], ⟨236, true, (203069/1000000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (203069/1000000)⟩, ⟨789, false, (191037/500000)⟩, ⟨57, false, (549267/1000000)⟩, ⟨268, true, (211833/1000000)⟩, ⟨267, true, (731/6250)⟩, ⟨568, false, (616913/1000000)⟩, ⟨68, true, (4889/31250)⟩, ⟨578, true, (33239/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨236, true, (203069/1000000)⟩, ⟨789, false, (191037/500000)⟩, ⟨57, false, (549267/1000000)⟩, ⟨268, true, (211833/1000000)⟩, ⟨267, true, (731/6250)⟩, ⟨568, false, (616913/1000000)⟩, ⟨68, true, (4889/31250)⟩, ⟨578, true, (33239/200000)⟩, ⟨489, true, (131861/1000000)⟩, ⟨579, true, (172207/1000000)⟩, ⟨29, true, (5571/50000)⟩, ⟨689, true, (167217/500000)⟩, ⟨468, true, (314729/1000000)⟩, ⟨369, true, (74963/250000)⟩, ⟨356, true, (335821/1000000)⟩, ⟨346, true, (9579/31250)⟩, ⟨279, true, (300637/1000000)⟩, ⟨259, true, (67853/200000)⟩, ⟨249, true, (449413/1000000)⟩, ⟨79, true, (326441/1000000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨367, true, (20043/200000)⟩, ⟨147, true, (9553/50000)⟩, ⟨78, true, (161033/1000000)⟩, ⟨246, true, (161893/1000000)⟩, ⟨156, true, (35507/250000)⟩, ⟨36, true, (157611/1000000)⟩, ⟨257, true, (149313/1000000)⟩, ⟨679, true, (106637/1000000)⟩, ⟨357, true, (108551/1000000)⟩, ⟨789, true, (134797/1000000)⟩, ⟨359, true, (15197/100000)⟩, ⟨69, true, (31701/250000)⟩, ⟨129, true, (711/6250)⟩, ⟨347, true, (104559/1000000)⟩, ⟨389, true, (132469/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨28, true, (103239/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 26, 29, 30, 33, 34, 37, 42, 44, 45, 46, 49, 51, 52, 53, 54, 59, 60, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 82, 84, 85, 87, 88, 89, 90, 97, 98, 99, 100, 101, 104, 106, 107, 109, 110, 114, 115, 116, 117, 119, 120, 121, 123] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [48, 11, 32, 6, 20, 55, 54], ⟨456, true, (200441/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [49, 31, 20, 24, 76, 68, 67], ⟨237, true, (101709/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [50, 32, 21, 25, 22, 57, 56], ⟨457, true, (27261/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [50, 37, 68, 1, 77, 74, 23], ⟨57, true, (366939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [51, 38, 69, 2, 76, 30, 73], ⟨67, true, (12763/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [52, 39, 70, 3, 69, 19, 4], ⟨567, true, (160331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,3, true⟩, [50, 19, 68, 6, 81, 57], ⟨36, false, (182199/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,9, true⟩, [51, 20, 69, 7, 17, 77], ⟨69, true, (130083/1000000)⟩⟩]
def state10 : List Endpoint := [⟨69, true, (130083/1000000)⟩, ⟨36, false, (182199/500000)⟩, ⟨567, true, (160331/1000000)⟩, ⟨67, true, (12763/125000)⟩, ⟨57, true, (366939/1000000)⟩, ⟨457, true, (27261/200000)⟩, ⟨237, true, (101709/500000)⟩, ⟨456, true, (200441/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 2,3, true⟩, [52, 21, 70, 8, 52], ⟨236, false, (360137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,9, true⟩, [53, 22, 71, 9, 53], ⟨369, false, (11423/25000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,9, false⟩, [54, 23, 72, 10, 28, 68], ⟨469, true, (209357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,9, false⟩, [55, 24, 73, 11, 28, 42], ⟨569, true, (15387/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,3, true⟩, [56, 68, 28, 10, 56], ⟨237, false, (44919/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,9, false⟩, [57, 69, 29, 11, 57], ⟨279, false, (456571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [58, 70, 30, 12, 75, 49], ⟨789, true, (138603/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [55, 40, 78, 79, 80, 12, 37], ⟨467, true, (10891/100000)⟩⟩]
def state11 : List Endpoint := [⟨467, true, (10891/100000)⟩, ⟨789, true, (138603/1000000)⟩, ⟨279, false, (456571/1000000)⟩, ⟨237, false, (44919/125000)⟩, ⟨569, true, (15387/100000)⟩, ⟨469, true, (209357/1000000)⟩, ⟨369, false, (11423/25000)⟩, ⟨236, false, (360137/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [2, 44, 78, 20, 14, 82], ⟨236, true, (13701/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [3, 45, 79, 21, 84, 74, 52], ⟨368, true, (10311/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 8,9, true⟩, [4, 46, 80, 22, 56, 19], ⟨689, false, (551253/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,5, false⟩, [9, 47, 75, 40, 65, 83, 36], ⟨257, false, (170619/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,4, false⟩, [10, 48, 76, 41, 35, 78], ⟨347, true, (29091/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [11, 49, 77, 42, 80, 33, 29], ⟨478, true, (146653/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [27, 75, 29, 16, 96, 94, 59], ⟨27, true, (1237/10000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 6,9, true⟩, [28, 76, 30, 17, 11, 34], ⟨679, true, (3441/31250)⟩⟩]
def state12 : List Endpoint := [⟨679, true, (3441/31250)⟩, ⟨27, true, (1237/10000)⟩, ⟨478, true, (146653/1000000)⟩, ⟨347, true, (29091/250000)⟩, ⟨257, false, (170619/500000)⟩, ⟨689, false, (551253/1000000)⟩, ⟨368, true, (10311/100000)⟩, ⟨236, true, (13701/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨679, true, (3441/31250)⟩, ⟨27, true, (1237/10000)⟩, ⟨478, true, (146653/1000000)⟩, ⟨347, true, (29091/250000)⟩, ⟨257, false, (170619/500000)⟩, ⟨689, false, (551253/1000000)⟩, ⟨368, true, (10311/100000)⟩, ⟨236, true, (13701/62500)⟩, ⟨467, true, (10891/100000)⟩, ⟨789, true, (138603/1000000)⟩, ⟨237, false, (44919/125000)⟩, ⟨569, true, (15387/100000)⟩, ⟨469, true, (209357/1000000)⟩, ⟨236, false, (360137/1000000)⟩, ⟨69, true, (130083/1000000)⟩, ⟨36, false, (182199/500000)⟩, ⟨567, true, (160331/1000000)⟩, ⟨67, true, (12763/125000)⟩, ⟨57, true, (366939/1000000)⟩, ⟨456, true, (200441/1000000)⟩, ⟨57, false, (549267/1000000)⟩, ⟨268, true, (211833/1000000)⟩, ⟨267, true, (731/6250)⟩, ⟨578, true, (33239/200000)⟩, ⟨579, true, (172207/1000000)⟩, ⟨367, true, (20043/200000)⟩, ⟨246, true, (161893/1000000)⟩, ⟨36, true, (157611/1000000)⟩, ⟨257, true, (149313/1000000)⟩, ⟨357, true, (108551/1000000)⟩, ⟨129, true, (711/6250)⟩, ⟨38, true, (243/2500)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (166001407571509/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 26, 27, 28, 31, 33, 45, 48, 50, 51, 53, 57, 60, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [5, 9, 0, 45, 27, 31, 61], ⟨37, true, (213073/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [6, 10, 1, 46, 8, 59, 58], ⟨237, true, (226127/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, false⟩, [7, 11, 2, 47, 23, 55], ⟨278, true, (21293/125000)⟩⟩, ⟨.polynomial 69, [20, 28], ⟨35, true, (709169/1000000)⟩⟩, ⟨.polynomial 70, [21, 49], ⟨58, true, (350977/500000)⟩⟩, ⟨.polynomial 0, [27, 30], ⟨239, true, (28961/40000)⟩⟩, ⟨.polynomial 0, [43, 31], ⟨267, false, (36481/250000)⟩⟩, ⟨.polynomial 0, [44, 29], ⟨367, false, (129179/1000000)⟩⟩]
def state13 : List Endpoint := [⟨367, false, (129179/1000000)⟩, ⟨267, false, (36481/250000)⟩, ⟨239, true, (28961/40000)⟩, ⟨58, true, (350977/500000)⟩, ⟨35, true, (709169/1000000)⟩, ⟨278, true, (21293/125000)⟩, ⟨237, true, (226127/1000000)⟩, ⟨37, true, (213073/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [30, 53], ⟨289, true, (71681/100000)⟩⟩, ⟨.polynomial 72, [52, 8, 57], ⟨79, false, (533257/1000000)⟩⟩, ⟨.polynomial 73, [70, 69, 29], ⟨45, true, (386441/1000000)⟩⟩, ⟨.polynomial 74, [52, 29, 34], ⟨78, false, (343361/1000000)⟩⟩, ⟨.polynomial 75, [29, 26, 12], ⟨79, true, (342299/1000000)⟩⟩, ⟨.polynomial 76, [11, 69, 16], ⟨234, true, (435491/1000000)⟩⟩, ⟨.polynomial 77, [12, 42, 43], ⟨235, true, (483991/1000000)⟩⟩, ⟨.polynomial 2, [52, 13, 63], ⟨279, false, (216931/500000)⟩⟩]
def state14 : List Endpoint := [⟨279, false, (216931/500000)⟩, ⟨235, true, (483991/1000000)⟩, ⟨234, true, (435491/1000000)⟩, ⟨79, true, (342299/1000000)⟩, ⟨78, false, (343361/1000000)⟩, ⟨45, true, (386441/1000000)⟩, ⟨79, false, (533257/1000000)⟩, ⟨289, true, (71681/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [72, 13, 18], ⟨248, true, (409997/1000000)⟩⟩, ⟨.polynomial 79, [43, 71, 29], ⟨249, true, (1857/4000)⟩⟩, ⟨.polynomial 80, [46, 15, 41], ⟨258, true, (121463/250000)⟩⟩, ⟨.polynomial 81, [74, 73, 30], ⟨259, true, (33987/100000)⟩⟩, ⟨.polynomial 82, [42, 74, 20], ⟨279, true, (40009/125000)⟩⟩, ⟨.polynomial 83, [46, 69, 21], ⟨369, true, (303327/1000000)⟩⟩, ⟨.polynomial 84, [30, 24, 67], ⟨468, true, (348563/1000000)⟩⟩, ⟨.polynomial 85, [68, 23, 32], ⟨689, true, (68343/200000)⟩⟩]
def state15 : List Endpoint := [⟨689, true, (68343/200000)⟩, ⟨468, true, (348563/1000000)⟩, ⟨369, true, (303327/1000000)⟩, ⟨279, true, (40009/125000)⟩, ⟨259, true, (33987/100000)⟩, ⟨258, true, (121463/250000)⟩, ⟨249, true, (1857/4000)⟩, ⟨248, true, (409997/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 3, [89, 19, 88, 55, 68], ⟨28, true, (5271/50000)⟩⟩, ⟨.polynomial 86, [90, 55, 88, 19, 63], ⟨29, true, (118053/1000000)⟩⟩, ⟨.polynomial 87, [88, 82, 27, 52, 19], ⟨24, true, (196507/1000000)⟩⟩, ⟨.polynomial 88, [25, 81, 21, 49, 11], ⟨236, true, (60913/250000)⟩⟩, ⟨.polynomial 8, [86, 78, 22, 79, 67], ⟨389, true, (1367/10000)⟩⟩, ⟨.polynomial 89, [10, 75, 9, 76, 65], ⟨589, true, (7257/62500)⟩⟩, ⟨.polynomial 90, [92, 55, 47, 2, 23], ⟨36, true, (234353/1000000)⟩⟩, ⟨.polynomial 91, [93, 9, 0, 85, 44], ⟨69, true, (138847/1000000)⟩⟩]
def state16 : List Endpoint := [⟨69, true, (138847/1000000)⟩, ⟨36, true, (234353/1000000)⟩, ⟨589, true, (7257/62500)⟩, ⟨389, true, (1367/10000)⟩, ⟨236, true, (60913/250000)⟩, ⟨24, true, (196507/1000000)⟩, ⟨29, true, (118053/1000000)⟩, ⟨28, true, (5271/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨69, true, (138847/1000000)⟩, ⟨36, true, (234353/1000000)⟩, ⟨589, true, (7257/62500)⟩, ⟨389, true, (1367/10000)⟩, ⟨236, true, (60913/250000)⟩, ⟨24, true, (196507/1000000)⟩, ⟨29, true, (118053/1000000)⟩, ⟨28, true, (5271/50000)⟩, ⟨689, true, (68343/200000)⟩, ⟨468, true, (348563/1000000)⟩, ⟨369, true, (303327/1000000)⟩, ⟨279, true, (40009/125000)⟩, ⟨259, true, (33987/100000)⟩, ⟨249, true, (1857/4000)⟩, ⟨248, true, (409997/1000000)⟩, ⟨279, false, (216931/500000)⟩, ⟨235, true, (483991/1000000)⟩, ⟨234, true, (435491/1000000)⟩, ⟨79, true, (342299/1000000)⟩, ⟨78, false, (343361/1000000)⟩, ⟨45, true, (386441/1000000)⟩, ⟨79, false, (533257/1000000)⟩, ⟨289, true, (71681/100000)⟩, ⟨367, false, (129179/1000000)⟩, ⟨267, false, (36481/250000)⟩, ⟨239, true, (28961/40000)⟩, ⟨35, true, (709169/1000000)⟩, ⟨237, true, (226127/1000000)⟩, ⟨27, true, (1237/10000)⟩, ⟨257, false, (170619/500000)⟩, ⟨368, true, (10311/100000)⟩, ⟨467, true, (10891/100000)⟩, ⟨237, false, (44919/125000)⟩, ⟨236, false, (360137/1000000)⟩, ⟨36, false, (182199/500000)⟩, ⟨567, true, (160331/1000000)⟩, ⟨67, true, (12763/125000)⟩, ⟨57, true, (366939/1000000)⟩, ⟨456, true, (200441/1000000)⟩, ⟨57, false, (549267/1000000)⟩, ⟨267, true, (731/6250)⟩, ⟨579, true, (172207/1000000)⟩, ⟨367, true, (20043/200000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 33, 36, 38, 40, 42, 45, 47, 48, 49, 50, 51, 52, 54, 56, 57, 64, 65, 66, 67, 72, 73, 74, 77, 78, 79, 80, 81, 84, 86, 87, 88, 90, 91, 92, 94, 96, 97] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [1, 50, 36, 30, 23], ⟨68, true, (31277/125000)⟩⟩, ⟨.polynomial 93, [5, 51, 41, 31, 24], ⟨268, true, (268769/1000000)⟩⟩, ⟨.polynomial 15, [30, 44, 38, 29, 26], ⟨37, true, (121587/500000)⟩⟩, ⟨.polynomial 94, [31, 34, 39, 61, 27], ⟨47, true, (31479/200000)⟩⟩, ⟨.polynomial 95, [1, 45, 41, 57, 25], ⟨357, true, (142523/1000000)⟩⟩, ⟨.polynomial 16, [2, 55, 41, 59, 28], ⟨78, true, (3884/15625)⟩⟩, ⟨.polynomial 16, [25, 29, 42, 60, 56], ⟨37, false, (23427/62500)⟩⟩, ⟨.polynomial 96, [1, 60, 25, 61, 0], ⟨789, true, (73301/500000)⟩⟩]
def state17 : List Endpoint := [⟨789, true, (73301/500000)⟩, ⟨37, false, (23427/62500)⟩, ⟨78, true, (3884/15625)⟩, ⟨357, true, (142523/1000000)⟩, ⟨47, true, (31479/200000)⟩, ⟨37, true, (121587/500000)⟩, ⟨268, true, (268769/1000000)⟩, ⟨68, true, (31277/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 97, [44, 0, 26, 58, 27], ⟨679, true, (68153/500000)⟩⟩, ⟨.polynomial 17, [36, 59, 49, 63, 32], ⟨278, true, (246999/1000000)⟩⟩, ⟨.polynomial 98, [5, 60, 64, 45, 33], ⟨578, true, (109017/500000)⟩⟩, ⟨.polynomial 99, [65, 2, 64, 61, 34], ⟨789, true, (41271/250000)⟩⟩, ⟨.polynomial 100, [26, 14, 34, 64, 56], ⟨489, true, (34571/250000)⟩⟩, ⟨.polynomial 101, [25, 0, 35, 64, 58], ⟨589, true, (129677/1000000)⟩⟩, ⟨.polynomial 102, [18, 10, 56, 19, 41, 75, 38], ⟨34, true, (541873/1000000)⟩⟩, ⟨.polynomial 25, [25, 20, 71, 0, 40, 76, 48], ⟨49, true, (61551/125000)⟩⟩]
def state18 : List Endpoint := [⟨49, true, (61551/125000)⟩, ⟨34, true, (541873/1000000)⟩, ⟨589, true, (129677/1000000)⟩, ⟨489, true, (34571/250000)⟩, ⟨789, true, (41271/250000)⟩, ⟨578, true, (109017/500000)⟩, ⟨278, true, (246999/1000000)⟩, ⟨679, true, (68153/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 103, [66, 1, 70, 77, 46, 12, 39], ⟨48, true, (72837/125000)⟩⟩, ⟨.polynomial 103, [40, 66, 71, 78, 47, 13, 67], ⟨34, false, (194603/250000)⟩⟩, ⟨.polynomial 104, [68, 2, 6, 79, 26, 14, 67], ⟨679, true, (152633/1000000)⟩⟩, ⟨.polynomial 105, [36, 79, 74, 81, 35, 80, 53], ⟨245, true, (133093/500000)⟩⟩, ⟨.polynomial 106, [30, 48, 76, 17, 45, 56, 53], ⟨79, true, (186127/500000)⟩⟩, ⟨.polynomial 27, [80, 0, 24, 49, 46, 15, 64], ⟨37, true, (2113/8000)⟩⟩, ⟨.polynomial 107, [74, 1, 8, 18, 73, 16, 61], ⟨489, true, (35569/250000)⟩⟩, ⟨.polynomial 108, [3, 22, 61, 30, 80, 6, 71], ⟨246, true, (161923/1000000)⟩⟩]
def state19 : List Endpoint := [⟨246, true, (161923/1000000)⟩, ⟨489, true, (35569/250000)⟩, ⟨37, true, (2113/8000)⟩, ⟨79, true, (186127/500000)⟩, ⟨245, true, (133093/500000)⟩, ⟨679, true, (152633/1000000)⟩, ⟨34, false, (194603/250000)⟩, ⟨48, true, (72837/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨246, true, (161923/1000000)⟩, ⟨489, true, (35569/250000)⟩, ⟨37, true, (2113/8000)⟩, ⟨79, true, (186127/500000)⟩, ⟨679, true, (152633/1000000)⟩, ⟨34, false, (194603/250000)⟩, ⟨49, true, (61551/125000)⟩, ⟨789, true, (41271/250000)⟩, ⟨578, true, (109017/500000)⟩, ⟨278, true, (246999/1000000)⟩, ⟨78, true, (3884/15625)⟩, ⟨268, true, (268769/1000000)⟩, ⟨68, true, (31277/125000)⟩, ⟨69, true, (138847/1000000)⟩, ⟨29, true, (118053/1000000)⟩, ⟨28, true, (5271/50000)⟩, ⟨689, true, (68343/200000)⟩, ⟨468, true, (348563/1000000)⟩, ⟨279, true, (40009/125000)⟩, ⟨249, true, (1857/4000)⟩, ⟨279, false, (216931/500000)⟩, ⟨45, true, (386441/1000000)⟩, ⟨367, false, (129179/1000000)⟩, ⟨267, false, (36481/250000)⟩, ⟨239, true, (28961/40000)⟩, ⟨35, true, (709169/1000000)⟩, ⟨27, true, (1237/10000)⟩, ⟨257, false, (170619/500000)⟩, ⟨368, true, (10311/100000)⟩, ⟨467, true, (10891/100000)⟩, ⟨237, false, (44919/125000)⟩, ⟨67, true, (12763/125000)⟩, ⟨57, true, (366939/1000000)⟩, ⟨367, true, (20043/200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 5, 6, 8, 12, 13, 14, 18, 22, 23, 24, 30, 31, 32, 33, 35, 37, 39, 44, 47, 48, 49, 50, 52, 53, 54, 55, 56, 60, 61, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 109, [23, 37, 29, 15, 46, 12, 10], ⟨246, false, (302233/1000000)⟩⟩, ⟨.polynomial 110, [13, 25, 17, 52, 14, 48, 36], ⟨236, true, (257679/1000000)⟩⟩, ⟨.polynomial 30, [12, 26, 9, 53, 5, 49, 37], ⟨237, true, (262349/1000000)⟩⟩, ⟨.polynomial 111, [41, 27, 10, 1, 7, 50, 33], ⟨689, true, (172627/500000)⟩⟩, ⟨.polynomial 112, [26, 38, 46, 4, 32, 50, 42], ⟨234, false, (651707/1000000)⟩⟩, ⟨.polynomial 31, [43, 24, 12, 5, 1, 51, 39], ⟨679, true, (15457/100000)⟩⟩, ⟨.polynomial 113, [46, 50, 7, 51, 45, 17, 5], ⟨589, true, (155099/1000000)⟩⟩, ⟨.polynomial 114, [50, 33, 28, 4, 32, 53, 12], ⟨257, true, (58649/250000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (58649/250000)⟩, ⟨589, true, (155099/1000000)⟩, ⟨679, true, (15457/100000)⟩, ⟨234, false, (651707/1000000)⟩, ⟨689, true, (172627/500000)⟩, ⟨237, true, (262349/1000000)⟩, ⟨236, true, (257679/1000000)⟩, ⟨246, false, (302233/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 115, [57, 17, 25, 34, 20, 54, 31], ⟨48, true, (612361/1000000)⟩⟩, ⟨.polynomial 116, [49, 27, 2, 55, 48, 18, 36], ⟨489, true, (98409/500000)⟩⟩, ⟨.polynomial 33, [43, 24, 41, 34, 12, 54, 30], ⟨36, true, (127137/500000)⟩⟩, ⟨.polynomial 117, [2, 52, 1, 13, 17, 53, 46], ⟨347, true, (17653/100000)⟩⟩, ⟨.polynomial 118, [48, 22, 20], ⟨57, false, (81977/200000)⟩⟩, ⟨.polynomial 118, [45, 23, 21], ⟨58, true, (833549/1000000)⟩⟩, ⟨.polynomial 51, [45, 27, 8], ⟨79, true, (395521/1000000)⟩⟩, ⟨.polynomial 119, [60, 7, 38], ⟨567, true, (22709/125000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (22709/125000)⟩, ⟨79, true, (395521/1000000)⟩, ⟨58, true, (833549/1000000)⟩, ⟨57, false, (81977/200000)⟩, ⟨347, true, (17653/100000)⟩, ⟨36, true, (127137/500000)⟩, ⟨489, true, (98409/500000)⟩, ⟨48, true, (612361/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨567, true, (22709/125000)⟩, ⟨79, true, (395521/1000000)⟩, ⟨58, true, (833549/1000000)⟩, ⟨57, false, (81977/200000)⟩, ⟨347, true, (17653/100000)⟩, ⟨36, true, (127137/500000)⟩, ⟨234, false, (651707/1000000)⟩, ⟨789, true, (41271/250000)⟩, ⟨578, true, (109017/500000)⟩, ⟨78, true, (3884/15625)⟩, ⟨239, true, (28961/40000)⟩, ⟨27, true, (1237/10000)⟩, ⟨67, true, (12763/125000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 11, 23, 24, 26, 40, 42, 47, 51, 52, 54, 62, 63, 64, 65, 66, 67] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 120, [0, 8, 15], ⟨568, true, (246353/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [4, 1, 13, 19, 21, 12], ⟨26, true, (48783/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [5, 2, 14, 20, 4, 11], ⟨68, true, (6601/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,7, true⟩, [17, 2, 0, 21, 6, 12], ⟨67, false, (10961/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [17, 11, 5, 13, 25, 21, 14], ⟨237, true, (6799/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [11, 9, 21, 0, 3, 10, 24], ⟨67, true, (469/4000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (469/4000)⟩, ⟨237, true, (6799/25000)⟩, ⟨67, false, (10961/100000)⟩, ⟨68, true, (6601/25000)⟩, ⟨26, true, (48783/500000)⟩, ⟨568, true, (246353/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 2) (low := (469/4000)) (high := (10961/100000))
    hstate22 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmppm
