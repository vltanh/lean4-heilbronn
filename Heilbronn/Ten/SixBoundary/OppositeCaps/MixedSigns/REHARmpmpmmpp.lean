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

/-! The scalar contradiction of the HA/RE route Rmpmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmpp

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

def facts : List SFact := [Bracket.fact (6,9,0) true, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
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
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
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
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 7 0 2 5 9
def clause : Clause := [[(-1,[25, 379]), (1,[259, 37]), (-1,[59, 237]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 9 0 3 4 5
def clause : Clause := [[(-1,[34, 569]), (-1,[345, 69]), (-1,[45, 369]), (1,[35, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 4 5 7 8
def clause : Clause := [[(1,[457, 68]), (-1,[578, 46]), (-1,[478, 56]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (-1,[57, 458]), (1,[58, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 5 3 4 6 9
def clause : Clause := [[(-1,[346, 59]), (1,[469, 35]), (-1,[369, 45]), (-1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (-1,[56, 468]), (1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    signed_clause hs C70.terms (by simpa [C70.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    signed_clause hs C77.terms (by
      have h := p.upper_area.2
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 67, 62], ⟨356, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [18, 62, 37], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [13, 64, 57], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [73, 65, 72, 68, 17], ⟨36, true, (145209/1000000)⟩⟩, ⟨.polynomial 4, [73, 61, 72, 63, 19], ⟨15, true, (107811/1000000)⟩⟩, ⟨.polynomial 5, [70, 65, 69, 67, 19], ⟨68, true, (68411/500000)⟩⟩, ⟨.polynomial 6, [83, 41, 75, 55, 15], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [76, 29, 2, 41, 9], ⟨59, true, (53977/500000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (53977/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (68411/500000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨36, true, (145209/1000000)⟩, ⟨568, false, (138099/200000)⟩, ⟨37, false, (100899/200000)⟩, ⟨356, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 41, 54, 48, 16], ⟨146, true, (149273/1000000)⟩⟩, ⟨.polynomial 9, [60, 31, 53, 46, 15], ⟨139, true, (210237/1000000)⟩⟩, ⟨.polynomial 10, [58, 32, 54, 38, 16], ⟨149, true, (1583/15625)⟩⟩, ⟨.polynomial 11, [72, 40, 64, 47, 9], ⟨579, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [5, 38, 72, 50, 24], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [64, 78, 46, 89, 59, 83, 26], ⟨236, true, (97733/1000000)⟩⟩, ⟨.polynomial 14, [51, 57, 36, 0, 48, 60, 14], ⟨256, true, (122167/1000000)⟩⟩, ⟨.polynomial 15, [81, 57, 41, 87, 75, 62, 27], ⟨257, true, (131659/1000000)⟩⟩]
def state1 : List Endpoint := [⟨257, true, (131659/1000000)⟩, ⟨256, true, (122167/1000000)⟩, ⟨236, true, (97733/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨149, true, (1583/15625)⟩, ⟨139, true, (210237/1000000)⟩, ⟨146, true, (149273/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 52, 63, 85, 88, 57, 25], ⟨47, true, (61209/500000)⟩⟩, ⟨.polynomial 17, [0, 51, 70, 58, 80, 53, 34], ⟨479, true, (26971/250000)⟩⟩, ⟨.polynomial 18, [74, 5, 39, 87, 12, 54, 17], ⟨78, true, (125061/1000000)⟩⟩, ⟨.polynomial 19, [67, 55, 64, 60, 66, 56, 28], ⟨147, true, (176599/1000000)⟩⟩, ⟨.polynomial 20, [86, 53, 82, 60, 85, 57, 36], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 21, [86, 11, 75, 61, 84, 54, 37], ⟨469, true, (5743/40000)⟩⟩, ⟨.polynomial 22, [84, 54, 78, 59, 83, 55, 38], ⟨567, true, (25411/200000)⟩⟩, ⟨.polynomial 23, [71, 52, 12, 73, 67, 62, 30], ⟨137, true, (96553/1000000)⟩⟩]
def state2 : List Endpoint := [⟨137, true, (96553/1000000)⟩, ⟨567, true, (25411/200000)⟩, ⟨469, true, (5743/40000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨147, true, (176599/1000000)⟩, ⟨78, true, (125061/1000000)⟩, ⟨479, true, (26971/250000)⟩, ⟨47, true, (61209/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 51, 93, 71, 99, 63, 33], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 25, [94, 46, 61, 19, 86, 56, 22], ⟨37, true, (149477/1000000)⟩⟩, ⟨.polynomial 26, [99, 88, 11], ⟨25, true, (308167/1000000)⟩⟩, ⟨.polynomial 27, [1, 2, 66], ⟨34, true, (46767/125000)⟩⟩, ⟨.polynomial 28, [93, 90, 7], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 29, [94, 83, 7], ⟨49, true, (13183/40000)⟩⟩, ⟨.polynomial 30, [5, 11, 53], ⟨48, true, (8743/25000)⟩⟩, ⟨.polynomial 31, [93, 87, 8], ⟨57, true, (62611/200000)⟩⟩]
def state3 : List Endpoint := [⟨57, true, (62611/200000)⟩, ⟨48, true, (8743/25000)⟩, ⟨49, true, (13183/40000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (46767/125000)⟩, ⟨25, true, (308167/1000000)⟩, ⟨37, true, (149477/1000000)⟩, ⟨47, true, (131659/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82, 16, 68], ⟨235, true, (317659/1000000)⟩⟩, ⟨.polynomial 33, [72, 62, 15], ⟨349, true, (73471/250000)⟩⟩, ⟨.polynomial 34, [70, 63, 22], ⟨359, true, (288863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 20, 97, 108, 92, 79, 57], ⟨169, true, (5919/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 79, 90, 109, 105, 3, 1], ⟨356, true, (365721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [56, 80, 91, 110, 11, 87, 66], ⟨367, true, (103003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [55, 74, 6, 12, 98, 25], ⟨578, true, (54269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 75, 7, 13, 96, 29, 61], ⟨179, true, (134873/1000000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (134873/1000000)⟩, ⟨578, true, (54269/500000)⟩, ⟨367, true, (103003/1000000)⟩, ⟨356, true, (365721/1000000)⟩, ⟨169, true, (5919/50000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨349, true, (73471/250000)⟩, ⟨235, true, (317659/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨179, true, (134873/1000000)⟩, ⟨578, true, (54269/500000)⟩, ⟨367, true, (103003/1000000)⟩, ⟨356, true, (365721/1000000)⟩, ⟨169, true, (5919/50000)⟩, ⟨359, true, (288863/1000000)⟩, ⟨349, true, (73471/250000)⟩, ⟨235, true, (317659/1000000)⟩, ⟨57, true, (62611/200000)⟩, ⟨48, true, (8743/25000)⟩, ⟨49, true, (13183/40000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (46767/125000)⟩, ⟨25, true, (308167/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨137, true, (96553/1000000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨147, true, (176599/1000000)⟩, ⟨78, true, (125061/1000000)⟩, ⟨479, true, (26971/250000)⟩, ⟨256, true, (122167/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (1583/15625)⟩, ⟨146, true, (149273/1000000)⟩, ⟨59, true, (53977/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (145209/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 25, 27, 29, 31, 32, 33, 36, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 73, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 92, 93, 94, 97, 98, 100, 102, 105, 109, 111, 112, 113, 114, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [41, 55, 72, 26, 10, 6, 22], ⟨469, true, (40153/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [42, 56, 73, 27, 70, 54, 1], ⟨679, true, (64211/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [41, 18, 76, 77, 14, 78], ⟨36, true, (751/5000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [42, 19, 77, 78, 12, 76], ⟨68, true, (146767/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [43, 20, 78, 79, 85, 72, 11], ⟨236, true, (75373/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [44, 21, 79, 80, 47, 66], ⟨356, false, (612623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [45, 22, 80, 81, 42, 56], ⟨568, false, (616913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [45, 30, 79, 82, 85, 72, 70], ⟨267, true, (28993/250000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (28993/250000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨236, true, (75373/500000)⟩, ⟨68, true, (146767/1000000)⟩, ⟨36, true, (751/5000)⟩, ⟨679, true, (64211/500000)⟩, ⟨469, true, (40153/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [44, 9, 26, 16, 89, 15, 75], ⟨237, true, (25011/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [44, 68, 74, 0, 22, 85, 20], ⟨57, true, (4689/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [45, 69, 75, 1, 89, 7, 85], ⟨67, true, (5053/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [46, 70, 76, 2, 31, 14, 27], ⟨567, true, (169071/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [43, 16, 74, 76, 77, 29, 31], ⟨467, true, (683/6250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 30, 28, 72, 18, 62, 60], ⟨579, true, (132463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 33, 67, 73, 69, 37, 18], ⟨167, true, (102189/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 3, 17, 71, 73, 65, 63], ⟨478, true, (24247/200000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (24247/200000)⟩, ⟨167, true, (102189/1000000)⟩, ⟨579, true, (132463/1000000)⟩, ⟨467, true, (683/6250)⟩, ⟨567, true, (169071/1000000)⟩, ⟨67, true, (5053/50000)⟩, ⟨57, true, (4689/12500)⟩, ⟨237, true, (25011/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [43, 2, 69, 72, 97, 29, 93], ⟨27, true, (142547/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [10, 63, 18, 5, 93, 14, 42], ⟨37, true, (49123/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [11, 64, 19, 6, 91, 14], ⟨78, true, (65221/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [12, 65, 20, 7, 26, 14, 86], ⟨237, true, (137027/1000000)⟩⟩, ⟨.polynomial 35, [9, 22], ⟨35, true, (710913/1000000)⟩⟩, ⟨.polynomial 36, [10, 67], ⟨58, true, (70091/100000)⟩⟩, ⟨.polynomial 37, [4, 36, 81], ⟨34, true, (421151/1000000)⟩⟩, ⟨.polynomial 1, [65, 13, 79], ⟨37, false, (3267/8000)⟩⟩]
def state7 : List Endpoint := [⟨37, false, (3267/8000)⟩, ⟨34, true, (421151/1000000)⟩, ⟨58, true, (70091/100000)⟩, ⟨35, true, (710913/1000000)⟩, ⟨237, true, (137027/1000000)⟩, ⟨78, true, (65221/500000)⟩, ⟨37, true, (49123/250000)⟩, ⟨27, true, (142547/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨37, false, (3267/8000)⟩, ⟨34, true, (421151/1000000)⟩, ⟨58, true, (70091/100000)⟩, ⟨35, true, (710913/1000000)⟩, ⟨237, true, (137027/1000000)⟩, ⟨78, true, (65221/500000)⟩, ⟨37, true, (49123/250000)⟩, ⟨27, true, (142547/1000000)⟩, ⟨478, true, (24247/200000)⟩, ⟨167, true, (102189/1000000)⟩, ⟨579, true, (132463/1000000)⟩, ⟨467, true, (683/6250)⟩, ⟨67, true, (5053/50000)⟩, ⟨57, true, (4689/12500)⟩, ⟨267, true, (28993/250000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨236, true, (75373/500000)⟩, ⟨36, true, (751/5000)⟩, ⟨679, true, (64211/500000)⟩, ⟨469, true, (40153/250000)⟩, ⟨169, true, (5919/50000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨25, true, (308167/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨59, true, (53977/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 28, 35, 37, 38, 45, 48, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 94, 95, 96, 98, 99, 101, 103, 104, 105] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 1, [40, 6, 52], ⟨57, false, (587003/1000000)⟩⟩, ⟨.polynomial 38, [19, 65, 52], ⟨13, true, (1681/5000)⟩⟩, ⟨.polynomial 39, [26, 7, 10], ⟨48, true, (47917/125000)⟩⟩, ⟨.polynomial 40, [69, 65, 23], ⟨49, true, (86653/250000)⟩⟩, ⟨.polynomial 41, [16, 66, 23], ⟨79, true, (161241/500000)⟩⟩, ⟨.polynomial 42, [22, 63, 56], ⟨123, true, (168373/500000)⟩⟩, ⟨.polynomial 43, [64, 20, 15], ⟨127, true, (311161/1000000)⟩⟩, ⟨.polynomial 44, [65, 64, 28], ⟨129, true, (15219/50000)⟩⟩]
def state8 : List Endpoint := [⟨129, true, (15219/50000)⟩, ⟨127, true, (311161/1000000)⟩, ⟨123, true, (168373/500000)⟩, ⟨79, true, (161241/500000)⟩, ⟨49, true, (86653/250000)⟩, ⟨48, true, (47917/125000)⟩, ⟨13, true, (1681/5000)⟩, ⟨57, false, (587003/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [60, 57, 18], ⟨359, true, (318463/1000000)⟩⟩, ⟨.polynomial 46, [20, 17, 53], ⟨468, true, (64703/200000)⟩⟩, ⟨.polynomial 47, [80, 32, 33, 11, 50], ⟨24, true, (93909/500000)⟩⟩, ⟨.polynomial 3, [12, 76, 14, 77, 48], ⟨36, true, (15919/100000)⟩⟩, ⟨.polynomial 4, [15, 75, 10, 38, 50], ⟨15, true, (30503/250000)⟩⟩, ⟨.polynomial 5, [79, 15, 10, 78, 50], ⟨68, true, (30493/200000)⟩⟩, ⟨.polynomial 6, [84, 39, 17, 75, 47], ⟨38, true, (3121/31250)⟩⟩, ⟨.polynomial 7, [18, 60, 2, 6, 43], ⟨59, true, (59881/500000)⟩⟩]
def state9 : List Endpoint := [⟨59, true, (59881/500000)⟩, ⟨38, true, (3121/31250)⟩, ⟨68, true, (30493/200000)⟩, ⟨15, true, (30503/250000)⟩, ⟨36, true, (15919/100000)⟩, ⟨24, true, (93909/500000)⟩, ⟨468, true, (64703/200000)⟩, ⟨359, true, (318463/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [10, 61, 8, 69, 47], ⟨139, true, (58251/250000)⟩⟩, ⟨.polynomial 10, [77, 62, 9, 65, 48], ⟨149, true, (21021/200000)⟩⟩, ⟨.polynomial 11, [31, 67, 13, 70, 18], ⟨579, true, (79433/500000)⟩⟩, ⟨.polynomial 12, [4, 65, 21, 73, 55], ⟨358, true, (49451/500000)⟩⟩, ⟨.polynomial 48, [23, 77, 11, 88, 4, 37, 58], ⟨256, true, (135567/1000000)⟩⟩, ⟨.polynomial 49, [77, 28, 43, 25, 24, 80, 62], ⟨257, true, (162227/1000000)⟩⟩, ⟨.polynomial 16, [11, 74, 81, 25, 29, 78, 55], ⟨47, true, (134381/1000000)⟩⟩, ⟨.polynomial 17, [0, 14, 18, 79, 19, 75, 63], ⟨479, true, (131043/1000000)⟩⟩]
def state10 : List Endpoint := [⟨479, true, (131043/1000000)⟩, ⟨47, true, (134381/1000000)⟩, ⟨257, true, (162227/1000000)⟩, ⟨256, true, (135567/1000000)⟩, ⟨358, true, (49451/500000)⟩, ⟨579, true, (79433/500000)⟩, ⟨149, true, (21021/200000)⟩, ⟨139, true, (58251/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [36, 4, 68, 27, 10, 76, 40], ⟨78, true, (147381/1000000)⟩⟩, ⟨.polynomial 19, [85, 77, 18, 81, 84, 78, 58], ⟨147, true, (90937/500000)⟩⟩, ⟨.polynomial 20, [48, 77, 91, 81, 92, 79, 65], ⟨456, true, (25257/125000)⟩⟩, ⟨.polynomial 50, [50, 76, 11, 31, 94, 79, 27], ⟨259, true, (173901/1000000)⟩⟩, ⟨.polynomial 51, [50, 78, 74, 34, 25, 80, 63], ⟨347, true, (101267/1000000)⟩⟩, ⟨.polynomial 24, [99, 76, 32, 88, 52, 0, 62], ⟨47, true, (70367/500000)⟩⟩, ⟨.polynomial 52, [33, 51, 21, 94, 14, 81, 68], ⟨156, true, (18603/125000)⟩⟩, ⟨.polynomial 26, [99, 96, 10], ⟨25, true, (321567/1000000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (321567/1000000)⟩, ⟨156, true, (18603/125000)⟩, ⟨47, true, (70367/500000)⟩, ⟨347, true, (101267/1000000)⟩, ⟨259, true, (173901/1000000)⟩, ⟨456, true, (25257/125000)⟩, ⟨147, true, (90937/500000)⟩, ⟨78, true, (147381/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [38, 2, 3], ⟨34, true, (438493/1000000)⟩⟩, ⟨.polynomial 53, [21, 97, 84], ⟨13, true, (34519/100000)⟩⟩, ⟨.polynomial 28, [100, 99, 7], ⟨45, true, (48507/125000)⟩⟩, ⟨.polynomial 54, [39, 94, 6], ⟨234, true, (165647/500000)⟩⟩, ⟨.polynomial 32, [40, 14, 88], ⟨235, true, (196127/500000)⟩⟩, ⟨.polynomial 55, [16, 95, 6], ⟨125, true, (377391/1000000)⟩⟩, ⟨.polynomial 33, [9, 87, 14], ⟨349, true, (32531/100000)⟩⟩, ⟨.polynomial 34, [91, 88, 20], ⟨359, true, (172433/500000)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (172433/500000)⟩, ⟨349, true, (32531/100000)⟩, ⟨125, true, (377391/1000000)⟩, ⟨235, true, (196127/500000)⟩, ⟨234, true, (165647/500000)⟩, ⟨45, true, (48507/125000)⟩, ⟨13, true, (34519/100000)⟩, ⟨34, true, (438493/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [83, 19, 105, 108, 103, 32, 85], ⟨169, true, (121843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [83, 98, 103, 109, 44, 4, 1], ⟨356, true, (209047/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [84, 99, 104, 110, 48, 46, 91], ⟨367, true, (14891/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [85, 100, 105, 111, 56, 21, 24], ⟨567, true, (49441/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [84, 96, 57, 50, 10, 72], ⟨137, false, (92937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [85, 97, 58, 51, 47, 25], ⟨578, true, (116697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [86, 98, 59, 52, 30, 6], ⟨579, true, (80151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 99, 60, 53, 110, 30, 92], ⟨179, true, (76459/500000)⟩⟩]
def state13 : List Endpoint := [⟨179, true, (76459/500000)⟩, ⟨579, true, (80151/500000)⟩, ⟨578, true, (116697/1000000)⟩, ⟨137, false, (92937/250000)⟩, ⟨567, true, (49441/250000)⟩, ⟨367, true, (14891/125000)⟩, ⟨356, true, (209047/500000)⟩, ⟨169, true, (121843/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨179, true, (76459/500000)⟩, ⟨579, true, (80151/500000)⟩, ⟨578, true, (116697/1000000)⟩, ⟨137, false, (92937/250000)⟩, ⟨567, true, (49441/250000)⟩, ⟨367, true, (14891/125000)⟩, ⟨356, true, (209047/500000)⟩, ⟨169, true, (121843/1000000)⟩, ⟨359, true, (172433/500000)⟩, ⟨349, true, (32531/100000)⟩, ⟨125, true, (377391/1000000)⟩, ⟨235, true, (196127/500000)⟩, ⟨234, true, (165647/500000)⟩, ⟨45, true, (48507/125000)⟩, ⟨34, true, (438493/1000000)⟩, ⟨25, true, (321567/1000000)⟩, ⟨47, true, (70367/500000)⟩, ⟨347, true, (101267/1000000)⟩, ⟨259, true, (173901/1000000)⟩, ⟨456, true, (25257/125000)⟩, ⟨147, true, (90937/500000)⟩, ⟨78, true, (147381/1000000)⟩, ⟨479, true, (131043/1000000)⟩, ⟨257, true, (162227/1000000)⟩, ⟨358, true, (49451/500000)⟩, ⟨149, true, (21021/200000)⟩, ⟨59, true, (59881/500000)⟩, ⟨38, true, (3121/31250)⟩, ⟨36, true, (15919/100000)⟩, ⟨468, true, (64703/200000)⟩, ⟨129, true, (15219/50000)⟩, ⟨123, true, (168373/500000)⟩, ⟨79, true, (161241/500000)⟩, ⟨49, true, (86653/250000)⟩, ⟨57, false, (587003/1000000)⟩, ⟨35, true, (710913/1000000)⟩, ⟨67, true, (5053/50000)⟩, ⟨57, true, (4689/12500)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 33, 36, 38, 40, 42, 43, 44, 47, 51, 60, 61, 63, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [52, 63, 76, 28, 33, 9, 25], ⟨469, true, (34033/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [53, 64, 77, 29, 33, 62, 1], ⟨679, true, (34947/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [52, 21, 79, 80, 16, 37], ⟨36, true, (40407/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [53, 22, 80, 81, 85, 15, 14], ⟨236, true, (168589/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [38, 8, 40, 81, 55, 12, 65], ⟨369, false, (97549/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [53, 7, 26, 42, 87, 16, 78], ⟨237, true, (143319/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [53, 23, 77, 0, 21, 41, 19], ⟨57, true, (97717/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [54, 24, 78, 1, 87, 4, 85], ⟨67, true, (10267/100000)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (10267/100000)⟩, ⟨57, true, (97717/250000)⟩, ⟨237, true, (143319/1000000)⟩, ⟨369, false, (97549/200000)⟩, ⟨236, true, (168589/1000000)⟩, ⟨36, true, (40407/250000)⟩, ⟨679, true, (34947/250000)⟩, ⟨469, true, (34033/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [53, 71, 78, 4, 26, 16, 66], ⟨569, true, (13989/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [52, 16, 78, 79, 80, 29, 31], ⟨467, true, (5699/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [52, 32, 71, 27, 41, 82, 40], ⟨127, true, (83717/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [50, 15, 16, 75, 77, 70, 40], ⟨478, true, (127993/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [52, 13, 73, 76, 94, 27, 91], ⟨27, true, (72101/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [51, 70, 15, 17, 48, 10, 40], ⟨37, true, (50917/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [52, 71, 16, 18, 25, 10, 87], ⟨237, true, (152411/1000000)⟩⟩, ⟨.polynomial 35, [7, 20], ⟨35, true, (91081/125000)⟩⟩]
def state15 : List Endpoint := [⟨35, true, (91081/125000)⟩, ⟨237, true, (152411/1000000)⟩, ⟨37, true, (50917/250000)⟩, ⟨27, true, (72101/500000)⟩, ⟨478, true, (127993/1000000)⟩, ⟨127, true, (83717/250000)⟩, ⟨467, true, (5699/50000)⟩, ⟨569, true, (13989/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [8, 73], ⟨58, true, (17563/25000)⟩⟩, ⟨.polynomial 37, [3, 33, 34], ⟨34, true, (445669/1000000)⟩⟩, ⟨.polynomial 1, [71, 11, 82], ⟨37, false, (392627/1000000)⟩⟩, ⟨.polynomial 1, [72, 5, 83], ⟨57, false, (579827/1000000)⟩⟩, ⟨.polynomial 38, [17, 96, 83], ⟨13, true, (86907/250000)⟩⟩, ⟨.polynomial 39, [37, 42, 9], ⟨48, true, (104027/250000)⟩⟩, ⟨.polynomial 40, [100, 96, 21], ⟨49, true, (71233/200000)⟩⟩, ⟨.polynomial 56, [100, 15, 27], ⟨57, true, (196717/500000)⟩⟩]
def state16 : List Endpoint := [⟨57, true, (196717/500000)⟩, ⟨49, true, (71233/200000)⟩, ⟨48, true, (104027/250000)⟩, ⟨13, true, (86907/250000)⟩, ⟨57, false, (579827/1000000)⟩, ⟨37, false, (392627/1000000)⟩, ⟨34, true, (445669/1000000)⟩, ⟨58, true, (17563/25000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [16, 98, 22], ⟨79, true, (167729/500000)⟩⟩, ⟨.polynomial 57, [10, 48, 89], ⟨235, true, (203819/500000)⟩⟩, ⟨.polynomial 42, [22, 96, 89], ⟨123, true, (354589/1000000)⟩⟩, ⟨.polynomial 44, [97, 96, 34], ⟨129, true, (307843/1000000)⟩⟩, ⟨.polynomial 45, [92, 89, 29], ⟨359, true, (173151/500000)⟩⟩, ⟨.polynomial 46, [19, 17, 86], ⟨468, true, (334973/1000000)⟩⟩, ⟨.polynomial 3, [12, 107, 14, 108, 80], ⟨36, true, (165131/1000000)⟩⟩, ⟨.polynomial 4, [15, 106, 10, 57, 82], ⟨15, true, (65169/500000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (65169/500000)⟩, ⟨36, true, (165131/1000000)⟩, ⟨468, true, (334973/1000000)⟩, ⟨359, true, (173151/500000)⟩, ⟨129, true, (307843/1000000)⟩, ⟨123, true, (354589/1000000)⟩, ⟨235, true, (203819/500000)⟩, ⟨79, true, (167729/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨15, true, (65169/500000)⟩, ⟨36, true, (165131/1000000)⟩, ⟨468, true, (334973/1000000)⟩, ⟨359, true, (173151/500000)⟩, ⟨129, true, (307843/1000000)⟩, ⟨123, true, (354589/1000000)⟩, ⟨235, true, (203819/500000)⟩, ⟨79, true, (167729/500000)⟩, ⟨57, true, (196717/500000)⟩, ⟨49, true, (71233/200000)⟩, ⟨48, true, (104027/250000)⟩, ⟨57, false, (579827/1000000)⟩, ⟨37, false, (392627/1000000)⟩, ⟨34, true, (445669/1000000)⟩, ⟨58, true, (17563/25000)⟩, ⟨35, true, (91081/125000)⟩, ⟨237, true, (152411/1000000)⟩, ⟨37, true, (50917/250000)⟩, ⟨27, true, (72101/500000)⟩, ⟨127, true, (83717/250000)⟩, ⟨569, true, (13989/100000)⟩, ⟨67, true, (10267/100000)⟩, ⟨369, false, (97549/200000)⟩, ⟨236, true, (168589/1000000)⟩, ⟨137, false, (92937/250000)⟩, ⟨356, true, (209047/500000)⟩, ⟨169, true, (121843/1000000)⟩, ⟨125, true, (377391/1000000)⟩, ⟨45, true, (48507/125000)⟩, ⟨25, true, (321567/1000000)⟩, ⟨47, true, (70367/500000)⟩, ⟨78, true, (147381/1000000)⟩, ⟨358, true, (49451/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 27, 28, 35, 38, 39, 42, 45, 47, 48, 53, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 5, [73, 14, 10, 72, 45], ⟨68, true, (1573/10000)⟩⟩, ⟨.polynomial 6, [78, 33, 16, 69, 42], ⟨38, true, (1597/15625)⟩⟩, ⟨.polynomial 58, [30, 61, 10, 65, 50], ⟨457, true, (24153/250000)⟩⟩, ⟨.polynomial 7, [18, 56, 3, 6, 39], ⟨59, true, (128809/1000000)⟩⟩, ⟨.polynomial 59, [10, 57, 31, 7, 40], ⟨259, true, (192359/1000000)⟩⟩, ⟨.polynomial 9, [10, 58, 9, 65, 44], ⟨139, true, (14827/62500)⟩⟩, ⟨.polynomial 10, [73, 59, 10, 61, 45], ⟨149, true, (105623/1000000)⟩⟩, ⟨.polynomial 60, [15, 64, 38, 66, 19], ⟨578, true, (1281/10000)⟩⟩]
def state18 : List Endpoint := [⟨578, true, (1281/10000)⟩, ⟨149, true, (105623/1000000)⟩, ⟨139, true, (14827/62500)⟩, ⟨259, true, (192359/1000000)⟩, ⟨59, true, (128809/1000000)⟩, ⟨457, true, (24153/250000)⟩, ⟨38, true, (1597/15625)⟩, ⟨68, true, (1573/10000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 11, [16, 64, 15, 67, 20], ⟨579, true, (172649/1000000)⟩⟩, ⟨.polynomial 12, [7, 63, 23, 70, 53], ⟨358, true, (9939/100000)⟩⟩, ⟨.polynomial 48, [25, 74, 13, 85, 6, 33, 56], ⟨256, true, (7249/50000)⟩⟩, ⟨.polynomial 49, [74, 29, 39, 27, 26, 77, 60], ⟨257, true, (86921/500000)⟩⟩, ⟨.polynomial 17, [42, 15, 19, 75, 21, 71, 60], ⟨479, true, (140663/1000000)⟩⟩, ⟨.polynomial 18, [34, 3, 65, 28, 12, 72, 47], ⟨78, true, (151149/1000000)⟩⟩, ⟨.polynomial 19, [81, 73, 33, 77, 80, 74, 55], ⟨147, true, (92881/500000)⟩⟩, ⟨.polynomial 20, [43, 73, 87, 77, 88, 75, 62], ⟨456, true, (101977/500000)⟩⟩]
def state19 : List Endpoint := [⟨456, true, (101977/500000)⟩, ⟨147, true, (92881/500000)⟩, ⟨78, true, (151149/1000000)⟩, ⟨479, true, (140663/1000000)⟩, ⟨257, true, (86921/500000)⟩, ⟨256, true, (7249/50000)⟩, ⟨358, true, (9939/100000)⟩, ⟨579, true, (172649/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [69, 17, 86, 41, 12, 74, 38], ⟨15, true, (27153/200000)⟩⟩, ⟨.polynomial 62, [70, 40, 21, 42, 12, 75, 56], ⟨369, true, (9819/50000)⟩⟩, ⟨.polynomial 51, [46, 75, 72, 35, 28, 77, 61], ⟨347, true, (21387/200000)⟩⟩, ⟨.polynomial 63, [46, 75, 72, 35, 23, 78, 43], ⟨259, true, (209553/1000000)⟩⟩, ⟨.polynomial 24, [97, 17, 35, 86, 49, 1, 61], ⟨47, true, (147593/1000000)⟩⟩, ⟨.polynomial 52, [36, 47, 24, 92, 17, 79, 67], ⟨156, true, (158419/1000000)⟩⟩, ⟨.polynomial 64, [35, 42, 85, 91, 50, 4, 70], ⟨469, true, (85589/500000)⟩⟩, ⟨.polynomial 26, [98, 95, 12], ⟨25, true, (16549/50000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (16549/50000)⟩, ⟨469, true, (85589/500000)⟩, ⟨156, true, (158419/1000000)⟩, ⟨47, true, (147593/1000000)⟩, ⟨259, true, (209553/1000000)⟩, ⟨347, true, (21387/200000)⟩, ⟨369, true, (9819/50000)⟩, ⟨15, true, (27153/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 27, [41, 3, 5], ⟨34, true, (114549/250000)⟩⟩, ⟨.polynomial 53, [26, 96, 83], ⟨13, true, (351131/1000000)⟩⟩, ⟨.polynomial 28, [99, 98, 10], ⟨45, true, (194977/500000)⟩⟩, ⟨.polynomial 29, [100, 96, 4], ⟨49, true, (178589/500000)⟩⟩, ⟨.polynomial 54, [44, 94, 9], ⟨234, true, (176173/500000)⟩⟩, ⟨.polynomial 32, [45, 17, 88], ⟨235, true, (419253/1000000)⟩⟩, ⟨.polynomial 55, [19, 95, 8], ⟨125, true, (396399/1000000)⟩⟩, ⟨.polynomial 33, [12, 87, 18], ⟨349, true, (170299/500000)⟩⟩]
def state21 : List Endpoint := [⟨349, true, (170299/500000)⟩, ⟨125, true, (396399/1000000)⟩, ⟨235, true, (419253/1000000)⟩, ⟨234, true, (176173/500000)⟩, ⟨49, true, (178589/500000)⟩, ⟨45, true, (194977/500000)⟩, ⟨13, true, (351131/1000000)⟩, ⟨34, true, (114549/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [91, 88, 23], ⟨359, true, (358649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [84, 22, 105, 108, 103, 37, 86], ⟨169, true, (30579/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [84, 98, 103, 109, 49, 4, 1], ⟨356, true, (217459/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [85, 99, 104, 110, 52, 51, 91], ⟨367, true, (30781/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 100, 105, 111, 44, 24, 27], ⟨567, true, (105983/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [85, 2, 109, 38, 85], ⟨36, false, (348577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [86, 3, 110, 39, 36, 81], ⟨68, false, (84433/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, false⟩, [87, 4, 111, 40, 12, 102], ⟨456, true, (1033/5000)⟩⟩]
def state22 : List Endpoint := [⟨456, true, (1033/5000)⟩, ⟨68, false, (84433/250000)⟩, ⟨36, false, (348577/1000000)⟩, ⟨567, true, (105983/500000)⟩, ⟨367, true, (30781/250000)⟩, ⟨356, true, (217459/500000)⟩, ⟨169, true, (30579/250000)⟩, ⟨359, true, (358649/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨456, true, (1033/5000)⟩, ⟨68, false, (84433/250000)⟩, ⟨36, false, (348577/1000000)⟩, ⟨567, true, (105983/500000)⟩, ⟨367, true, (30781/250000)⟩, ⟨356, true, (217459/500000)⟩, ⟨169, true, (30579/250000)⟩, ⟨359, true, (358649/1000000)⟩, ⟨349, true, (170299/500000)⟩, ⟨125, true, (396399/1000000)⟩, ⟨235, true, (419253/1000000)⟩, ⟨234, true, (176173/500000)⟩, ⟨49, true, (178589/500000)⟩, ⟨45, true, (194977/500000)⟩, ⟨13, true, (351131/1000000)⟩, ⟨34, true, (114549/250000)⟩, ⟨25, true, (16549/50000)⟩, ⟨47, true, (147593/1000000)⟩, ⟨259, true, (209553/1000000)⟩, ⟨347, true, (21387/200000)⟩, ⟨15, true, (27153/200000)⟩, ⟨147, true, (92881/500000)⟩, ⟨78, true, (151149/1000000)⟩, ⟨479, true, (140663/1000000)⟩, ⟨358, true, (9939/100000)⟩, ⟨578, true, (1281/10000)⟩, ⟨149, true, (105623/1000000)⟩, ⟨139, true, (14827/62500)⟩, ⟨59, true, (128809/1000000)⟩, ⟨38, true, (1597/15625)⟩, ⟨36, true, (165131/1000000)⟩, ⟨468, true, (334973/1000000)⟩, ⟨129, true, (307843/1000000)⟩, ⟨123, true, (354589/1000000)⟩, ⟨79, true, (167729/500000)⟩, ⟨57, true, (196717/500000)⟩, ⟨57, false, (579827/1000000)⟩, ⟨35, true, (91081/125000)⟩, ⟨237, true, (152411/1000000)⟩, ⟨37, true, (50917/250000)⟩, ⟨67, true, (10267/100000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 25, 26, 27, 30, 32, 33, 34, 36, 38, 41, 42, 44, 45, 47, 48, 51, 55, 56, 57, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [56, 66, 35, 39, 14, 44], ⟨137, false, (88201/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [57, 67, 36, 40, 29, 8], ⟨579, true, (87327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 68, 37, 41, 79, 29, 63], ⟨179, true, (157741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [58, 68, 81, 33, 15, 11, 29], ⟨469, true, (8709/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [59, 69, 82, 34, 38, 67, 1], ⟨679, true, (143363/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [58, 5, 84, 85, 20, 42], ⟨36, true, (166893/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 6, 85, 86, 90, 17, 16], ⟨236, true, (87673/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [43, 10, 47, 86, 61, 14, 70], ⟨369, false, (95533/200000)⟩⟩]
def state23 : List Endpoint := [⟨369, false, (95533/200000)⟩, ⟨236, true, (87673/500000)⟩, ⟨36, true, (166893/1000000)⟩, ⟨679, true, (143363/1000000)⟩, ⟨469, true, (8709/50000)⟩, ⟨179, true, (157741/1000000)⟩, ⟨579, true, (87327/500000)⟩, ⟨137, false, (88201/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 27, 81, 46, 24, 45, 21], ⟨57, true, (200317/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [59, 28, 82, 47, 91, 3, 89], ⟨67, true, (25853/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [58, 75, 82, 3, 28, 17, 71], ⟨569, true, (18357/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [57, 17, 82, 83, 22, 80, 19], ⟨346, true, (374407/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [58, 18, 83, 84, 85, 33, 35], ⟨467, true, (116213/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 36, 76, 32, 46, 87, 45], ⟨127, true, (170383/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [56, 17, 18, 80, 82, 76, 45], ⟨478, true, (129733/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [58, 13, 78, 81, 99, 31, 96], ⟨27, true, (36341/250000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (36341/250000)⟩, ⟨478, true, (129733/1000000)⟩, ⟨127, true, (170383/500000)⟩, ⟨467, true, (116213/1000000)⟩, ⟨346, true, (374407/1000000)⟩, ⟨569, true, (18357/125000)⟩, ⟨67, true, (25853/250000)⟩, ⟨57, true, (200317/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [57, 76, 41, 19, 53, 10, 45], ⟨37, true, (8403/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [58, 77, 42, 20, 27, 10, 92], ⟨237, true, (159281/1000000)⟩⟩, ⟨.polynomial 35, [8, 22], ⟨35, true, (366693/500000)⟩⟩, ⟨.polynomial 36, [9, 79], ⟨58, true, (351631/500000)⟩⟩, ⟨.polynomial 37, [3, 37, 39], ⟨34, true, (464603/1000000)⟩⟩, ⟨.polynomial 1, [77, 12, 87], ⟨37, false, (382861/1000000)⟩⟩, ⟨.polynomial 1, [78, 5, 88], ⟨57, false, (28671/50000)⟩⟩, ⟨.polynomial 65, [103, 102, 23], ⟨45, true, (1963/5000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (1963/5000)⟩, ⟨57, false, (28671/50000)⟩, ⟨37, false, (382861/1000000)⟩, ⟨34, true, (464603/1000000)⟩, ⟨58, true, (351631/500000)⟩, ⟨35, true, (366693/500000)⟩, ⟨237, true, (159281/1000000)⟩, ⟨37, true, (8403/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨45, true, (1963/5000)⟩, ⟨57, false, (28671/50000)⟩, ⟨37, false, (382861/1000000)⟩, ⟨34, true, (464603/1000000)⟩, ⟨58, true, (351631/500000)⟩, ⟨35, true, (366693/500000)⟩, ⟨237, true, (159281/1000000)⟩, ⟨37, true, (8403/40000)⟩, ⟨27, true, (36341/250000)⟩, ⟨478, true, (129733/1000000)⟩, ⟨127, true, (170383/500000)⟩, ⟨467, true, (116213/1000000)⟩, ⟨346, true, (374407/1000000)⟩, ⟨569, true, (18357/125000)⟩, ⟨67, true, (25853/250000)⟩, ⟨369, false, (95533/200000)⟩, ⟨236, true, (87673/500000)⟩, ⟨679, true, (143363/1000000)⟩, ⟨469, true, (8709/50000)⟩, ⟨579, true, (87327/500000)⟩, ⟨137, false, (88201/250000)⟩, ⟨68, false, (84433/250000)⟩, ⟨36, false, (348577/1000000)⟩, ⟨567, true, (105983/500000)⟩, ⟨356, true, (217459/500000)⟩, ⟨169, true, (30579/250000)⟩, ⟨125, true, (396399/1000000)⟩, ⟨25, true, (16549/50000)⟩, ⟨47, true, (147593/1000000)⟩, ⟨259, true, (209553/1000000)⟩, ⟨15, true, (27153/200000)⟩, ⟨78, true, (151149/1000000)⟩, ⟨358, true, (9939/100000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 27, 29, 30, 33, 40, 41, 42, 44, 46, 48, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [28, 31, 9], ⟨48, true, (17139/40000)⟩⟩, ⟨.polynomial 40, [72, 68, 19], ⟨49, true, (18009/50000)⟩⟩, ⟨.polynomial 56, [72, 16, 25], ⟨57, true, (204189/500000)⟩⟩, ⟨.polynomial 41, [17, 70, 20], ⟨79, true, (13591/40000)⟩⟩, ⟨.polynomial 42, [20, 67, 60], ⟨123, true, (180673/500000)⟩⟩, ⟨.polynomial 44, [68, 67, 30], ⟨129, true, (77079/250000)⟩⟩, ⟨.polynomial 45, [63, 60, 25], ⟨359, true, (180327/500000)⟩⟩, ⟨.polynomial 46, [18, 16, 58], ⟨468, true, (169473/500000)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (169473/500000)⟩, ⟨359, true, (180327/500000)⟩, ⟨129, true, (77079/250000)⟩, ⟨123, true, (180673/500000)⟩, ⟨79, true, (13591/40000)⟩, ⟨57, true, (204189/500000)⟩, ⟨49, true, (18009/50000)⟩, ⟨48, true, (17139/40000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 3, [11, 78, 13, 79, 52], ⟨36, true, (8423/50000)⟩⟩, ⟨.polynomial 5, [80, 13, 8, 79, 53], ⟨68, true, (19893/125000)⟩⟩, ⟨.polynomial 6, [85, 42, 15, 76, 50], ⟨38, true, (51427/500000)⟩⟩, ⟨.polynomial 7, [16, 63, 41, 4, 47], ⟨59, true, (133679/1000000)⟩⟩, ⟨.polynomial 66, [9, 5, 0, 69, 59], ⟨579, true, (9111/50000)⟩⟩, ⟨.polynomial 9, [8, 65, 7, 71, 52], ⟨139, true, (29787/125000)⟩⟩, ⟨.polynomial 67, [85, 38, 84, 26, 36], ⟨456, true, (215927/1000000)⟩⟩, ⟨.polynomial 60, [12, 70, 46, 72, 17], ⟨578, true, (135913/1000000)⟩⟩]
def state27 : List Endpoint := [⟨578, true, (135913/1000000)⟩, ⟨456, true, (215927/1000000)⟩, ⟨139, true, (29787/125000)⟩, ⟨579, true, (9111/50000)⟩, ⟨59, true, (133679/1000000)⟩, ⟨38, true, (51427/500000)⟩, ⟨68, true, (19893/125000)⟩, ⟨36, true, (8423/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 12, [5, 69, 20, 75, 59], ⟨358, true, (99561/1000000)⟩⟩, ⟨.polynomial 68, [1, 88, 26, 87, 70, 31, 38], ⟨457, true, (50813/500000)⟩⟩, ⟨.polynomial 48, [23, 80, 11, 91, 6, 34, 63], ⟨256, true, (149149/1000000)⟩⟩, ⟨.polynomial 49, [80, 27, 19, 25, 24, 83, 67], ⟨257, true, (35723/200000)⟩⟩, ⟨.polynomial 17, [48, 13, 16, 81, 18, 77, 67], ⟨479, true, (18353/125000)⟩⟩, ⟨.polynomial 18, [35, 4, 72, 26, 11, 78, 55], ⟨78, true, (152297/1000000)⟩⟩, ⟨.polynomial 19, [87, 79, 32, 83, 86, 80, 62], ⟨147, true, (186729/1000000)⟩⟩, ⟨.polynomial 61, [75, 14, 91, 47, 11, 79, 38], ⟨15, true, (71751/500000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (71751/500000)⟩, ⟨147, true, (186729/1000000)⟩, ⟨78, true, (152297/1000000)⟩, ⟨479, true, (18353/125000)⟩, ⟨257, true, (35723/200000)⟩, ⟨256, true, (149149/1000000)⟩, ⟨457, true, (50813/500000)⟩, ⟨358, true, (99561/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 62, [76, 40, 18, 48, 53, 80, 63], ⟨369, true, (205593/1000000)⟩⟩, ⟨.polynomial 51, [25, 80, 78, 32, 24, 82, 67], ⟨347, true, (109409/1000000)⟩⟩, ⟨.polynomial 63, [52, 80, 78, 32, 20, 83, 46], ⟨259, true, (227751/1000000)⟩⟩, ⟨.polynomial 24, [102, 9, 32, 91, 54, 1, 67], ⟨47, true, (151221/1000000)⟩⟩, ⟨.polynomial 52, [33, 53, 21, 97, 16, 84, 73], ⟨156, true, (3233/20000)⟩⟩, ⟨.polynomial 64, [32, 42, 90, 96, 29, 4, 76], ⟨469, true, (183037/1000000)⟩⟩, ⟨.polynomial 26, [103, 100, 11], ⟨25, true, (335149/1000000)⟩⟩, ⟨.polynomial 27, [38, 3, 5], ⟨34, true, (94141/200000)⟩⟩]
def state29 : List Endpoint := [⟨34, true, (94141/200000)⟩, ⟨25, true, (335149/1000000)⟩, ⟨469, true, (183037/1000000)⟩, ⟨156, true, (3233/20000)⟩, ⟨47, true, (151221/1000000)⟩, ⟨259, true, (227751/1000000)⟩, ⟨347, true, (109409/1000000)⟩, ⟨369, true, (205593/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨34, true, (94141/200000)⟩, ⟨25, true, (335149/1000000)⟩, ⟨469, true, (183037/1000000)⟩, ⟨156, true, (3233/20000)⟩, ⟨47, true, (151221/1000000)⟩, ⟨259, true, (227751/1000000)⟩, ⟨347, true, (109409/1000000)⟩, ⟨369, true, (205593/1000000)⟩, ⟨15, true, (71751/500000)⟩, ⟨147, true, (186729/1000000)⟩, ⟨78, true, (152297/1000000)⟩, ⟨479, true, (18353/125000)⟩, ⟨257, true, (35723/200000)⟩, ⟨256, true, (149149/1000000)⟩, ⟨358, true, (99561/1000000)⟩, ⟨578, true, (135913/1000000)⟩, ⟨456, true, (215927/1000000)⟩, ⟨139, true, (29787/125000)⟩, ⟨579, true, (9111/50000)⟩, ⟨59, true, (133679/1000000)⟩, ⟨38, true, (51427/500000)⟩, ⟨36, true, (8423/50000)⟩, ⟨468, true, (169473/500000)⟩, ⟨129, true, (77079/250000)⟩, ⟨79, true, (13591/40000)⟩, ⟨57, true, (204189/500000)⟩, ⟨57, false, (28671/50000)⟩, ⟨35, true, (366693/500000)⟩, ⟨237, true, (159281/1000000)⟩, ⟨37, true, (8403/40000)⟩, ⟨67, true, (25853/250000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 33, 37, 38, 39, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 69, [45, 25, 55], ⟨37, false, (375117/1000000)⟩⟩, ⟨.polynomial 53, [22, 68, 55], ⟨13, true, (17723/50000)⟩⟩, ⟨.polynomial 28, [71, 70, 18], ⟨45, true, (401927/1000000)⟩⟩, ⟨.polynomial 29, [72, 68, 5], ⟨49, true, (369037/1000000)⟩⟩, ⟨.polynomial 54, [32, 66, 10], ⟨234, true, (36169/100000)⟩⟩, ⟨.polynomial 32, [33, 17, 60], ⟨235, true, (26931/62500)⟩⟩, ⟨.polynomial 55, [19, 67, 9], ⟨125, true, (403799/1000000)⟩⟩, ⟨.polynomial 33, [13, 59, 18], ⟨349, true, (349233/1000000)⟩⟩]
def state30 : List Endpoint := [⟨349, true, (349233/1000000)⟩, ⟨125, true, (403799/1000000)⟩, ⟨235, true, (26931/62500)⟩, ⟨234, true, (36169/100000)⟩, ⟨49, true, (369037/1000000)⟩, ⟨45, true, (401927/1000000)⟩, ⟨13, true, (17723/50000)⟩, ⟨37, false, (375117/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 34, [63, 60, 26], ⟨359, true, (18411/50000)⟩⟩, ⟨.polynomial 70, [4], ⟨123, true, (36169/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 23, 78, 81, 76, 33, 60], ⟨169, true, (6119/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 71, 76, 82, 38, 5, 2], ⟨356, true, (111/250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [59, 72, 77, 83, 41, 40, 64], ⟨367, true, (31369/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [60, 73, 78, 84, 38, 25, 31], ⟨567, true, (219949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [59, 2, 82, 35, 59], ⟨36, false, (67899/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, false⟩, [60, 3, 83, 36, 12, 74], ⟨456, true, (108353/500000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (108353/500000)⟩, ⟨36, false, (67899/200000)⟩, ⟨567, true, (219949/1000000)⟩, ⟨367, true, (31369/250000)⟩, ⟨356, true, (111/250)⟩, ⟨169, true, (6119/50000)⟩, ⟨123, true, (36169/100000)⟩, ⟨359, true, (18411/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [61, 71, 41, 45, 14, 50], ⟨137, false, (337507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [62, 72, 42, 46, 36, 8], ⟨579, true, (37149/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 73, 43, 47, 84, 35, 68], ⟨179, true, (20087/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 73, 86, 40, 43, 71, 0], ⟨679, true, (36263/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [62, 4, 88, 89, 20, 47], ⟨36, true, (84659/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 5, 89, 90, 94, 16, 15], ⟨236, true, (178297/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [48, 8, 52, 90, 70, 34], ⟨256, false, (419129/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [49, 9, 53, 91, 66, 14, 75], ⟨369, false, (117587/250000)⟩⟩]
def state32 : List Endpoint := [⟨369, false, (117587/250000)⟩, ⟨256, false, (419129/1000000)⟩, ⟨236, true, (178297/1000000)⟩, ⟨36, true, (84659/500000)⟩, ⟨679, true, (36263/250000)⟩, ⟨179, true, (20087/125000)⟩, ⟨579, true, (37149/200000)⟩, ⟨137, false, (337507/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [63, 30, 86, 52, 95, 3, 93], ⟨67, true, (51877/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [61, 14, 85, 86, 20, 83, 17], ⟨346, true, (38177/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [62, 15, 86, 87, 88, 35, 37], ⟨467, true, (117391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [62, 38, 79, 33, 17, 90, 50], ⟨127, true, (42839/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [60, 14, 15, 83, 85, 79, 50], ⟨478, true, (4073/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [62, 11, 81, 84, 102, 30, 99], ⟨27, true, (145879/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [61, 79, 45, 16, 57, 9, 50], ⟨37, true, (212549/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [62, 80, 46, 17, 25, 9, 95], ⟨237, true, (162729/1000000)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (162729/1000000)⟩, ⟨37, true, (212549/1000000)⟩, ⟨27, true, (145879/1000000)⟩, ⟨478, true, (4073/31250)⟩, ⟨127, true, (42839/125000)⟩, ⟨467, true, (117391/1000000)⟩, ⟨346, true, (38177/100000)⟩, ⟨67, true, (51877/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [7, 19], ⟨35, true, (9201/12500)⟩⟩, ⟨.polynomial 37, [2, 37, 39], ⟨34, true, (473179/1000000)⟩⟩, ⟨.polynomial 1, [79, 3, 89], ⟨57, false, (285473/500000)⟩⟩, ⟨.polynomial 65, [104, 103, 19], ⟨45, true, (201353/500000)⟩⟩, ⟨.polynomial 39, [40, 46, 7], ⟨48, true, (216927/500000)⟩⟩, ⟨.polynomial 56, [105, 12, 23], ⟨57, true, (416703/1000000)⟩⟩, ⟨.polynomial 71, [0, 48, 53], ⟨58, true, (704913/1000000)⟩⟩, ⟨.polynomial 41, [14, 104, 19], ⟨79, true, (170903/500000)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (170903/500000)⟩, ⟨58, true, (704913/1000000)⟩, ⟨57, true, (416703/1000000)⟩, ⟨48, true, (216927/500000)⟩, ⟨45, true, (201353/500000)⟩, ⟨57, false, (285473/500000)⟩, ⟨34, true, (473179/1000000)⟩, ⟨35, true, (9201/12500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨79, true, (170903/500000)⟩, ⟨58, true, (704913/1000000)⟩, ⟨57, true, (416703/1000000)⟩, ⟨48, true, (216927/500000)⟩, ⟨45, true, (201353/500000)⟩, ⟨57, false, (285473/500000)⟩, ⟨34, true, (473179/1000000)⟩, ⟨35, true, (9201/12500)⟩, ⟨237, true, (162729/1000000)⟩, ⟨37, true, (212549/1000000)⟩, ⟨27, true, (145879/1000000)⟩, ⟨478, true, (4073/31250)⟩, ⟨127, true, (42839/125000)⟩, ⟨467, true, (117391/1000000)⟩, ⟨346, true, (38177/100000)⟩, ⟨67, true, (51877/500000)⟩, ⟨369, false, (117587/250000)⟩, ⟨256, false, (419129/1000000)⟩, ⟨236, true, (178297/1000000)⟩, ⟨579, true, (37149/200000)⟩, ⟨137, false, (337507/1000000)⟩, ⟨36, false, (67899/200000)⟩, ⟨567, true, (219949/1000000)⟩, ⟨356, true, (111/250)⟩, ⟨169, true, (6119/50000)⟩, ⟨349, true, (349233/1000000)⟩, ⟨125, true, (403799/1000000)⟩, ⟨49, true, (369037/1000000)⟩, ⟨37, false, (375117/1000000)⟩, ⟨25, true, (335149/1000000)⟩, ⟨47, true, (151221/1000000)⟩, ⟨259, true, (227751/1000000)⟩, ⟨369, true, (205593/1000000)⟩, ⟨15, true, (71751/500000)⟩, ⟨78, true, (152297/1000000)⟩, ⟨358, true, (99561/1000000)⟩, ⟨578, true, (135913/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨356, false, (612623/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 28, 29, 32, 33, 36, 39, 41, 44, 45, 47, 48, 50, 54, 55, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [66, 65, 24], ⟨129, true, (15419/50000)⟩⟩, ⟨.polynomial 45, [62, 59, 20], ⟨359, true, (74349/200000)⟩⟩, ⟨.polynomial 46, [15, 13, 57], ⟨468, true, (340727/1000000)⟩⟩, ⟨.polynomial 3, [9, 76, 10, 77, 51], ⟨36, true, (34009/200000)⟩⟩, ⟨.polynomial 5, [78, 5, 7, 77, 52], ⟨68, true, (40033/250000)⟩⟩, ⟨.polynomial 6, [83, 40, 12, 74, 49], ⟨38, true, (12901/125000)⟩⟩, ⟨.polynomial 72, [13, 63, 10, 41, 52], ⟨345, true, (30961/250000)⟩⟩, ⟨.polynomial 7, [14, 63, 40, 5, 47], ⟨59, true, (34741/250000)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (34741/250000)⟩, ⟨345, true, (30961/250000)⟩, ⟨38, true, (12901/125000)⟩, ⟨68, true, (40033/250000)⟩, ⟨36, true, (34009/200000)⟩, ⟨468, true, (340727/1000000)⟩, ⟨359, true, (74349/200000)⟩, ⟨129, true, (15419/50000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 66, [10, 6, 0, 69, 59], ⟨579, true, (191479/1000000)⟩⟩, ⟨.polynomial 73, [13, 45, 11, 66, 55], ⟨457, true, (106659/1000000)⟩⟩, ⟨.polynomial 67, [84, 33, 83, 24, 31], ⟨456, true, (7069/31250)⟩⟩, ⟨.polynomial 60, [13, 70, 45, 72, 39], ⟨578, true, (141067/1000000)⟩⟩, ⟨.polynomial 12, [6, 69, 13, 75, 59], ⟨358, true, (99809/1000000)⟩⟩, ⟨.polynomial 74, [27, 5, 45, 17, 38, 86, 64], ⟨469, true, (96021/500000)⟩⟩, ⟨.polynomial 48, [21, 79, 12, 90, 6, 32, 63], ⟨256, true, (152269/1000000)⟩⟩, ⟨.polynomial 14, [77, 80, 71, 33, 13, 81, 32], ⟨139, true, (29947/125000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (29947/125000)⟩, ⟨256, true, (152269/1000000)⟩, ⟨469, true, (96021/500000)⟩, ⟨358, true, (99809/1000000)⟩, ⟨578, true, (141067/1000000)⟩, ⟨456, true, (7069/31250)⟩, ⟨457, true, (106659/1000000)⟩, ⟨579, true, (191479/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [9, 26, 20, 24, 23, 83, 68], ⟨257, true, (91327/500000)⟩⟩, ⟨.polynomial 17, [47, 15, 17, 10, 44, 78, 68], ⟨479, true, (37897/250000)⟩⟩, ⟨.polynomial 18, [33, 5, 73, 25, 13, 79, 56], ⟨78, true, (76477/500000)⟩⟩, ⟨.polynomial 19, [87, 80, 31, 12, 86, 81, 63], ⟨147, true, (187203/1000000)⟩⟩, ⟨.polynomial 61, [76, 16, 91, 43, 12, 80, 36], ⟨15, true, (148889/1000000)⟩⟩, ⟨.polynomial 62, [77, 39, 20, 44, 52, 81, 64], ⟨369, true, (52849/250000)⟩⟩, ⟨.polynomial 51, [26, 81, 79, 31, 25, 83, 68], ⟨347, true, (22263/200000)⟩⟩, ⟨.polynomial 63, [49, 81, 79, 31, 22, 84, 43], ⟨259, true, (6027/25000)⟩⟩]
def state37 : List Endpoint := [⟨259, true, (6027/25000)⟩, ⟨347, true, (22263/200000)⟩, ⟨369, true, (52849/250000)⟩, ⟨15, true, (148889/1000000)⟩, ⟨147, true, (187203/1000000)⟩, ⟨78, true, (76477/500000)⟩, ⟨479, true, (37897/250000)⟩, ⟨257, true, (91327/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [102, 14, 31, 91, 53, 1, 68], ⟨47, true, (15363/100000)⟩⟩, ⟨.polynomial 52, [32, 49, 23, 97, 17, 85, 74], ⟨156, true, (163913/1000000)⟩⟩, ⟨.polynomial 26, [102, 99, 11], ⟨25, true, (338269/1000000)⟩⟩, ⟨.polynomial 27, [36, 2, 4], ⟨34, true, (238747/500000)⟩⟩, ⟨.polynomial 69, [79, 30, 89], ⟨37, false, (45849/125000)⟩⟩, ⟨.polynomial 53, [25, 101, 89], ⟨13, true, (71209/200000)⟩⟩, ⟨.polynomial 28, [104, 103, 19], ⟨45, true, (25763/62500)⟩⟩, ⟨.polynomial 29, [105, 101, 17], ⟨49, true, (189021/500000)⟩⟩]
def state38 : List Endpoint := [⟨49, true, (189021/500000)⟩, ⟨45, true, (25763/62500)⟩, ⟨13, true, (71209/200000)⟩, ⟨37, false, (45849/125000)⟩, ⟨34, true, (238747/500000)⟩, ⟨25, true, (338269/1000000)⟩, ⟨156, true, (163913/1000000)⟩, ⟨47, true, (15363/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨49, true, (189021/500000)⟩, ⟨45, true, (25763/62500)⟩, ⟨13, true, (71209/200000)⟩, ⟨37, false, (45849/125000)⟩, ⟨34, true, (238747/500000)⟩, ⟨25, true, (338269/1000000)⟩, ⟨156, true, (163913/1000000)⟩, ⟨47, true, (15363/100000)⟩, ⟨259, true, (6027/25000)⟩, ⟨347, true, (22263/200000)⟩, ⟨369, true, (52849/250000)⟩, ⟨15, true, (148889/1000000)⟩, ⟨147, true, (187203/1000000)⟩, ⟨78, true, (76477/500000)⟩, ⟨479, true, (37897/250000)⟩, ⟨257, true, (91327/500000)⟩, ⟨139, true, (29947/125000)⟩, ⟨256, true, (152269/1000000)⟩, ⟨358, true, (99809/1000000)⟩, ⟨578, true, (141067/1000000)⟩, ⟨456, true, (7069/31250)⟩, ⟨579, true, (191479/1000000)⟩, ⟨59, true, (34741/250000)⟩, ⟨345, true, (30961/250000)⟩, ⟨38, true, (12901/125000)⟩, ⟨36, true, (34009/200000)⟩, ⟨468, true, (340727/1000000)⟩, ⟨129, true, (15419/50000)⟩, ⟨79, true, (170903/500000)⟩, ⟨57, true, (416703/1000000)⟩, ⟨57, false, (285473/500000)⟩, ⟨35, true, (9201/12500)⟩, ⟨237, true, (162729/1000000)⟩, ⟨37, true, (212549/1000000)⟩, ⟨478, true, (4073/31250)⟩, ⟨67, true, (51877/500000)⟩, ⟨567, true, (219949/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 28, 29, 31, 32, 34, 37, 39, 40, 41, 43, 47, 54, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [7, 13, 34], ⟨48, true, (10923/25000)⟩⟩, ⟨.polynomial 75, [30, 14, 20], ⟨58, true, (177681/250000)⟩⟩, ⟨.polynomial 54, [34, 67, 11], ⟨234, true, (91761/250000)⟩⟩, ⟨.polynomial 32, [35, 18, 62], ⟨235, true, (438383/1000000)⟩⟩, ⟨.polynomial 55, [21, 68, 10], ⟨125, true, (204591/500000)⟩⟩, ⟨.polynomial 33, [14, 61, 19], ⟨349, true, (355903/1000000)⟩⟩, ⟨.polynomial 34, [65, 62, 27], ⟨359, true, (377479/1000000)⟩⟩, ⟨.polynomial 76, [43, 26, 60], ⟨568, true, (7094/15625)⟩⟩]
def state39 : List Endpoint := [⟨568, true, (7094/15625)⟩, ⟨359, true, (377479/1000000)⟩, ⟨349, true, (355903/1000000)⟩, ⟨125, true, (204591/500000)⟩, ⟨235, true, (438383/1000000)⟩, ⟨234, true, (91761/250000)⟩, ⟨58, true, (177681/250000)⟩, ⟨48, true, (10923/25000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 70, [5], ⟨123, true, (91761/250000)⟩⟩, ⟨.polynomial 77, [32], ⟨135, false, (219039/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 27, 81, 84, 79, 37, 64], ⟨169, true, (122389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 74, 79, 85, 42, 7, 4], ⟨356, true, (225891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 75, 80, 86, 45, 44, 68], ⟨367, true, (5061/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 76, 81, 87, 42, 28, 34], ⟨567, true, (28209/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [63, 2, 85, 39, 63], ⟨36, false, (331713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [64, 74, 44, 48, 17, 5], ⟨137, false, (41109/125000)⟩⟩]
def state40 : List Endpoint := [⟨137, false, (41109/125000)⟩, ⟨36, false, (331713/1000000)⟩, ⟨567, true, (28209/125000)⟩, ⟨367, true, (5061/40000)⟩, ⟨356, true, (225891/500000)⟩, ⟨169, true, (122389/1000000)⟩, ⟨135, false, (219039/250000)⟩, ⟨123, true, (91761/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [65, 75, 45, 49, 38, 9], ⟨579, true, (38841/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 76, 46, 50, 86, 33, 71], ⟨179, true, (32537/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 76, 88, 43, 46, 74, 0], ⟨679, true, (146013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [65, 39, 90, 91, 23, 50], ⟨36, true, (170651/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [66, 40, 91, 92, 19, 18], ⟨68, true, (8069/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [67, 41, 92, 93, 97, 18, 17], ⟨236, true, (180103/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [52, 8, 57, 93, 74, 37], ⟨256, false, (16677/40000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [53, 9, 58, 94, 70, 16, 79], ⟨369, false, (466343/1000000)⟩⟩]
def state41 : List Endpoint := [⟨369, false, (466343/1000000)⟩, ⟨256, false, (16677/40000)⟩, ⟨236, true, (180103/1000000)⟩, ⟨68, true, (8069/50000)⟩, ⟨36, true, (170651/1000000)⟩, ⟨679, true, (146013/1000000)⟩, ⟨179, true, (32537/200000)⟩, ⟨579, true, (38841/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [68, 16, 3, 95, 73, 42], ⟨356, false, (152881/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [68, 34, 90, 57, 99, 5, 97], ⟨67, true, (103941/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [66, 15, 89, 90, 23, 88, 20], ⟨346, true, (96763/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [67, 16, 90, 91, 92, 39, 41], ⟨467, true, (118257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 42, 84, 37, 19, 94, 55], ⟨127, true, (344047/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [4, 15, 16, 88, 90, 84, 55], ⟨478, true, (65337/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [68, 13, 86, 89, 106, 35, 103], ⟨27, true, (29253/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [68, 84, 50, 17, 62, 11, 55], ⟨37, true, (42807/200000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (42807/200000)⟩, ⟨27, true, (29253/200000)⟩, ⟨478, true, (65337/500000)⟩, ⟨127, true, (344047/1000000)⟩, ⟨467, true, (118257/1000000)⟩, ⟨346, true, (96763/250000)⟩, ⟨67, true, (103941/1000000)⟩, ⟨356, false, (152881/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨37, true, (42807/200000)⟩, ⟨27, true, (29253/200000)⟩, ⟨478, true, (65337/500000)⟩, ⟨127, true, (344047/1000000)⟩, ⟨467, true, (118257/1000000)⟩, ⟨346, true, (96763/250000)⟩, ⟨67, true, (103941/1000000)⟩, ⟨356, false, (152881/250000)⟩, ⟨369, false, (466343/1000000)⟩, ⟨256, false, (16677/40000)⟩, ⟨236, true, (180103/1000000)⟩, ⟨679, true, (146013/1000000)⟩, ⟨579, true, (38841/200000)⟩, ⟨137, false, (41109/125000)⟩, ⟨36, false, (331713/1000000)⟩, ⟨567, true, (28209/125000)⟩, ⟨367, true, (5061/40000)⟩, ⟨356, true, (225891/500000)⟩, ⟨169, true, (122389/1000000)⟩, ⟨135, false, (219039/250000)⟩, ⟨349, true, (355903/1000000)⟩, ⟨125, true, (204591/500000)⟩, ⟨235, true, (438383/1000000)⟩, ⟨49, true, (189021/500000)⟩, ⟨45, true, (25763/62500)⟩, ⟨37, false, (45849/125000)⟩, ⟨25, true, (338269/1000000)⟩, ⟨47, true, (15363/100000)⟩, ⟨259, true, (6027/25000)⟩, ⟨347, true, (22263/200000)⟩, ⟨369, true, (52849/250000)⟩, ⟨15, true, (148889/1000000)⟩, ⟨78, true, (76477/500000)⟩, ⟨358, true, (99809/1000000)⟩, ⟨578, true, (141067/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 32, 33, 35, 37, 39, 40, 41, 42, 43, 45, 50, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [35, 51, 34, 15, 22, 10, 65], ⟨237, true, (20623/125000)⟩⟩, ⟨.polynomial 35, [7, 17], ⟨35, true, (184329/250000)⟩⟩, ⟨.polynomial 37, [2, 29, 31], ⟨34, true, (23949/50000)⟩⟩, ⟨.polynomial 1, [50, 3, 60], ⟨57, false, (28473/50000)⟩⟩, ⟨.polynomial 39, [31, 36, 6], ⟨48, true, (218629/500000)⟩⟩, ⟨.polynomial 56, [74, 11, 20], ⟨57, true, (422613/1000000)⟩⟩, ⟨.polynomial 71, [0, 38, 40], ⟨58, true, (358317/500000)⟩⟩, ⟨.polynomial 41, [13, 73, 18], ⟨79, true, (171477/500000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (171477/500000)⟩, ⟨58, true, (358317/500000)⟩, ⟨57, true, (422613/1000000)⟩, ⟨48, true, (218629/500000)⟩, ⟨57, false, (28473/50000)⟩, ⟨34, true, (23949/50000)⟩, ⟨35, true, (184329/250000)⟩, ⟨237, true, (20623/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [70, 69, 26], ⟨129, true, (308389/1000000)⟩⟩, ⟨.polynomial 45, [66, 63, 21], ⟨359, true, (76041/200000)⟩⟩, ⟨.polynomial 46, [14, 12, 61], ⟨468, true, (341931/1000000)⟩⟩, ⟨.polynomial 3, [8, 80, 9, 81, 55], ⟨36, true, (85517/500000)⟩⟩, ⟨.polynomial 5, [82, 5, 7, 81, 56], ⟨68, true, (162259/1000000)⟩⟩, ⟨.polynomial 6, [87, 46, 11, 78, 53], ⟨38, true, (103391/1000000)⟩⟩, ⟨.polynomial 72, [12, 67, 38, 47, 56], ⟨345, true, (125171/1000000)⟩⟩, ⟨.polynomial 7, [13, 67, 46, 5, 34], ⟨59, true, (17859/125000)⟩⟩]
def state44 : List Endpoint := [⟨59, true, (17859/125000)⟩, ⟨345, true, (125171/1000000)⟩, ⟨38, true, (103391/1000000)⟩, ⟨68, true, (162259/1000000)⟩, ⟨36, true, (85517/500000)⟩, ⟨468, true, (341931/1000000)⟩, ⟨359, true, (76041/200000)⟩, ⟨129, true, (308389/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 66, [10, 6, 0, 73, 63], ⟨579, true, (2481/12500)⟩⟩, ⟨.polynomial 73, [41, 51, 11, 70, 59], ⟨457, true, (111183/1000000)⟩⟩, ⟨.polynomial 67, [88, 35, 87, 23, 32], ⟨456, true, (235177/1000000)⟩⟩, ⟨.polynomial 60, [13, 74, 51, 76, 44], ⟨578, true, (72967/500000)⟩⟩, ⟨.polynomial 12, [6, 73, 13, 79, 63], ⟨358, true, (101279/1000000)⟩⟩, ⟨.polynomial 74, [26, 5, 51, 45, 41, 90, 68], ⟨469, true, (200271/1000000)⟩⟩, ⟨.polynomial 48, [20, 83, 12, 94, 6, 32, 67], ⟨256, true, (154481/1000000)⟩⟩, ⟨.polynomial 14, [81, 84, 75, 33, 13, 85, 32], ⟨139, true, (60783/250000)⟩⟩]
def state45 : List Endpoint := [⟨139, true, (60783/250000)⟩, ⟨256, true, (154481/1000000)⟩, ⟨469, true, (200271/1000000)⟩, ⟨358, true, (101279/1000000)⟩, ⟨578, true, (72967/500000)⟩, ⟨456, true, (235177/1000000)⟩, ⟨457, true, (111183/1000000)⟩, ⟨579, true, (2481/12500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 49, [9, 25, 48, 23, 22, 87, 72], ⟨257, true, (23257/125000)⟩⟩, ⟨.polynomial 17, [52, 15, 17, 10, 48, 82, 72], ⟨479, true, (15573/100000)⟩⟩, ⟨.polynomial 18, [32, 5, 77, 24, 13, 83, 33], ⟨78, true, (7701/50000)⟩⟩, ⟨.polynomial 19, [91, 84, 30, 12, 90, 85, 67], ⟨147, true, (47007/250000)⟩⟩, ⟨.polynomial 61, [80, 16, 95, 45, 12, 84, 36], ⟨15, true, (19087/125000)⟩⟩, ⟨.polynomial 62, [81, 39, 20, 46, 57, 85, 68], ⟨369, true, (27001/125000)⟩⟩, ⟨.polynomial 51, [54, 85, 83, 30, 25, 87, 72], ⟨347, true, (56421/500000)⟩⟩, ⟨.polynomial 63, [52, 85, 83, 30, 22, 88, 44], ⟨259, true, (249573/1000000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (249573/1000000)⟩, ⟨347, true, (56421/500000)⟩, ⟨369, true, (27001/125000)⟩, ⟨15, true, (19087/125000)⟩, ⟨147, true, (47007/250000)⟩, ⟨78, true, (7701/50000)⟩, ⟨479, true, (15573/100000)⟩, ⟨257, true, (23257/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨259, true, (249573/1000000)⟩, ⟨347, true, (56421/500000)⟩, ⟨369, true, (27001/125000)⟩, ⟨15, true, (19087/125000)⟩, ⟨147, true, (47007/250000)⟩, ⟨78, true, (7701/50000)⟩, ⟨479, true, (15573/100000)⟩, ⟨257, true, (23257/125000)⟩, ⟨139, true, (60783/250000)⟩, ⟨256, true, (154481/1000000)⟩, ⟨469, true, (200271/1000000)⟩, ⟨358, true, (101279/1000000)⟩, ⟨578, true, (72967/500000)⟩, ⟨456, true, (235177/1000000)⟩, ⟨457, true, (111183/1000000)⟩, ⟨579, true, (2481/12500)⟩, ⟨59, true, (17859/125000)⟩, ⟨345, true, (125171/1000000)⟩, ⟨38, true, (103391/1000000)⟩, ⟨36, true, (85517/500000)⟩, ⟨468, true, (341931/1000000)⟩, ⟨129, true, (308389/1000000)⟩, ⟨79, true, (171477/500000)⟩, ⟨57, true, (422613/1000000)⟩, ⟨57, false, (28473/50000)⟩, ⟨35, true, (184329/250000)⟩, ⟨237, true, (20623/125000)⟩, ⟨37, true, (42807/200000)⟩, ⟨478, true, (65337/500000)⟩, ⟨67, true, (103941/1000000)⟩, ⟨567, true, (28209/125000)⟩, ⟨25, true, (338269/1000000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 28, 30, 31, 32, 34, 38, 47, 58, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 24, [71, 14, 25, 60, 31, 1, 37], ⟨47, true, (4859/31250)⟩⟩, ⟨.polynomial 26, [70, 67, 10], ⟨25, true, (340481/1000000)⟩⟩, ⟨.polynomial 27, [29, 1, 3], ⟨34, true, (96473/200000)⟩⟩, ⟨.polynomial 69, [47, 26, 57], ⟨37, false, (180441/500000)⟩⟩, ⟨.polynomial 28, [71, 70, 17], ⟨45, true, (421177/1000000)⟩⟩, ⟨.polynomial 29, [72, 68, 15], ⟨49, true, (386271/1000000)⟩⟩, ⟨.polynomial 30, [5, 11, 34], ⟨48, true, (220091/500000)⟩⟩, ⟨.polynomial 75, [30, 12, 19], ⟨58, true, (722567/1000000)⟩⟩]
def state47 : List Endpoint := [⟨58, true, (722567/1000000)⟩, ⟨48, true, (220091/500000)⟩, ⟨49, true, (386271/1000000)⟩, ⟨45, true, (421177/1000000)⟩, ⟨37, false, (180441/500000)⟩, ⟨34, true, (96473/200000)⟩, ⟨25, true, (340481/1000000)⟩, ⟨47, true, (4859/31250)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 54, [34, 68, 9], ⟨234, true, (185413/500000)⟩⟩, ⟨.polynomial 32, [35, 16, 63], ⟨235, true, (11101/25000)⟩⟩, ⟨.polynomial 33, [11, 61, 16], ⟨349, true, (90393/250000)⟩⟩, ⟨.polynomial 34, [65, 62, 26], ⟨359, true, (2403/6250)⟩⟩, ⟨.polynomial 76, [42, 24, 60], ⟨568, true, (232303/500000)⟩⟩, ⟨.polynomial 70, [4], ⟨123, true, (185413/500000)⟩⟩, ⟨.polynomial 77, [31], ⟨135, false, (874829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 24, 81, 84, 79, 36, 64], ⟨169, true, (12239/100000)⟩⟩]
def state48 : List Endpoint := [⟨169, true, (12239/100000)⟩, ⟨135, false, (874829/1000000)⟩, ⟨123, true, (185413/500000)⟩, ⟨568, true, (232303/500000)⟩, ⟨359, true, (2403/6250)⟩, ⟨349, true, (90393/250000)⟩, ⟨235, true, (11101/25000)⟩, ⟨234, true, (185413/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 74, 79, 85, 41, 6, 4], ⟨356, true, (114381/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 75, 80, 86, 44, 43, 68], ⟨367, true, (127187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [64, 76, 81, 87, 41, 25, 33], ⟨567, true, (46031/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [63, 2, 85, 38, 63], ⟨36, false, (325971/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [64, 74, 43, 47, 36, 8], ⟨579, true, (200541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 75, 44, 48, 85, 29, 70], ⟨179, true, (41347/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 75, 87, 41, 44, 73, 0], ⟨679, true, (7349/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [64, 36, 89, 90, 20, 48], ⟨36, true, (17151/100000)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (17151/100000)⟩, ⟨679, true, (7349/50000)⟩, ⟨179, true, (41347/250000)⟩, ⟨579, true, (200541/1000000)⟩, ⟨36, false, (325971/1000000)⟩, ⟨567, true, (46031/200000)⟩, ⟨367, true, (127187/1000000)⟩, ⟨356, true, (114381/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 37, 90, 91, 17, 16], ⟨68, true, (10219/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [66, 38, 91, 92, 96, 16, 15], ⟨236, true, (18143/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [50, 7, 55, 92, 73, 33], ⟨256, false, (83091/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [51, 8, 56, 93, 69, 15, 78], ⟨369, false, (115923/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [67, 15, 3, 94, 72, 39], ⟨356, false, (152311/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [67, 30, 89, 55, 98, 5, 96], ⟨67, true, (52031/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [65, 14, 88, 89, 21, 87, 19], ⟨346, true, (391373/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [66, 15, 89, 90, 91, 35, 37], ⟨467, true, (59539/500000)⟩⟩]
def state50 : List Endpoint := [⟨467, true, (59539/500000)⟩, ⟨346, true, (391373/1000000)⟩, ⟨67, true, (52031/500000)⟩, ⟨356, false, (152311/250000)⟩, ⟨369, false, (115923/250000)⟩, ⟨256, false, (83091/200000)⟩, ⟨236, true, (18143/100000)⟩, ⟨68, true, (10219/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 38, 83, 33, 18, 93, 53], ⟨127, true, (17253/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [4, 14, 15, 87, 89, 83, 53], ⟨478, true, (65499/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [67, 13, 85, 88, 105, 32, 102], ⟨27, true, (73269/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [67, 83, 47, 16, 60, 11, 53], ⟨37, true, (215069/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [68, 84, 48, 17, 26, 10, 98], ⟨237, true, (83419/500000)⟩⟩, ⟨.polynomial 35, [7, 19], ⟨35, true, (738099/1000000)⟩⟩, ⟨.polynomial 37, [2, 37, 39], ⟨34, true, (483399/1000000)⟩⟩, ⟨.polynomial 1, [83, 3, 93], ⟨57, false, (284213/500000)⟩⟩]
def state51 : List Endpoint := [⟨57, false, (284213/500000)⟩, ⟨34, true, (483399/1000000)⟩, ⟨35, true, (738099/1000000)⟩, ⟨237, true, (83419/500000)⟩, ⟨37, true, (215069/1000000)⟩, ⟨27, true, (73269/500000)⟩, ⟨478, true, (65499/500000)⟩, ⟨127, true, (17253/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨57, false, (284213/500000)⟩, ⟨34, true, (483399/1000000)⟩, ⟨35, true, (738099/1000000)⟩, ⟨237, true, (83419/500000)⟩, ⟨37, true, (215069/1000000)⟩, ⟨27, true, (73269/500000)⟩, ⟨478, true, (65499/500000)⟩, ⟨127, true, (17253/50000)⟩, ⟨467, true, (59539/500000)⟩, ⟨346, true, (391373/1000000)⟩, ⟨67, true, (52031/500000)⟩, ⟨356, false, (152311/250000)⟩, ⟨369, false, (115923/250000)⟩, ⟨256, false, (83091/200000)⟩, ⟨236, true, (18143/100000)⟩, ⟨679, true, (7349/50000)⟩, ⟨579, true, (200541/1000000)⟩, ⟨36, false, (325971/1000000)⟩, ⟨567, true, (46031/200000)⟩, ⟨356, true, (114381/250000)⟩, ⟨169, true, (12239/100000)⟩, ⟨135, false, (874829/1000000)⟩, ⟨349, true, (90393/250000)⟩, ⟨49, true, (386271/1000000)⟩, ⟨45, true, (421177/1000000)⟩, ⟨37, false, (180441/500000)⟩, ⟨25, true, (340481/1000000)⟩, ⟨47, true, (4859/31250)⟩, ⟨259, true, (249573/1000000)⟩, ⟨369, true, (27001/125000)⟩, ⟨15, true, (19087/125000)⟩, ⟨78, true, (7701/50000)⟩, ⟨358, true, (101279/1000000)⟩, ⟨578, true, (72967/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 23, 24, 25, 29, 34, 35, 36, 38, 39, 40, 42, 43, 45, 51, 52, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 39, [27, 31, 6], ⟨48, true, (220253/500000)⟩⟩, ⟨.polynomial 56, [69, 11, 19], ⟨57, true, (427217/1000000)⟩⟩, ⟨.polynomial 71, [0, 33, 35], ⟨58, true, (727171/1000000)⟩⟩, ⟨.polynomial 41, [13, 68, 18], ⟨79, true, (172021/500000)⟩⟩, ⟨.polynomial 44, [65, 64, 24], ⟨129, true, (30839/100000)⟩⟩, ⟨.polynomial 45, [61, 58, 21], ⟨359, true, (386541/1000000)⟩⟩, ⟨.polynomial 46, [14, 12, 56], ⟨468, true, (85769/250000)⟩⟩, ⟨.polynomial 3, [8, 75, 9, 76, 50], ⟨36, true, (85883/500000)⟩⟩]
def state52 : List Endpoint := [⟨36, true, (85883/500000)⟩, ⟨468, true, (85769/250000)⟩, ⟨359, true, (386541/1000000)⟩, ⟨129, true, (30839/100000)⟩, ⟨79, true, (172021/500000)⟩, ⟨58, true, (727171/1000000)⟩, ⟨57, true, (427217/1000000)⟩, ⟨48, true, (220253/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 5, [77, 5, 7, 76, 51], ⟨68, true, (164197/1000000)⟩⟩, ⟨.polynomial 6, [82, 41, 11, 73, 48], ⟨38, true, (103669/1000000)⟩⟩, ⟨.polynomial 72, [12, 62, 34, 42, 51], ⟨345, true, (63491/500000)⟩⟩, ⟨.polynomial 7, [13, 62, 41, 5, 32], ⟨59, true, (145933/1000000)⟩⟩, ⟨.polynomial 66, [10, 6, 0, 68, 58], ⟨579, true, (20389/100000)⟩⟩, ⟨.polynomial 73, [37, 46, 11, 65, 54], ⟨457, true, (57727/500000)⟩⟩, ⟨.polynomial 67, [83, 33, 82, 23, 31], ⟨456, true, (242191/1000000)⟩⟩, ⟨.polynomial 60, [13, 69, 46, 71, 40], ⟨578, true, (29957/200000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (29957/200000)⟩, ⟨456, true, (242191/1000000)⟩, ⟨457, true, (57727/500000)⟩, ⟨579, true, (20389/100000)⟩, ⟨59, true, (145933/1000000)⟩, ⟨345, true, (63491/500000)⟩, ⟨38, true, (103669/1000000)⟩, ⟨68, true, (164197/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 12, [6, 68, 13, 74, 58], ⟨358, true, (20523/200000)⟩⟩, ⟨.polynomial 74, [26, 5, 46, 41, 39, 85, 63], ⟨469, true, (207323/1000000)⟩⟩, ⟨.polynomial 48, [20, 78, 12, 89, 6, 32, 62], ⟨256, true, (78079/500000)⟩⟩, ⟨.polynomial 14, [76, 79, 70, 33, 13, 80, 32], ⟨139, true, (61427/250000)⟩⟩, ⟨.polynomial 49, [9, 25, 44, 23, 22, 82, 67], ⟨257, true, (189219/1000000)⟩⟩, ⟨.polynomial 17, [48, 15, 17, 10, 44, 77, 67], ⟨479, true, (159399/1000000)⟩⟩, ⟨.polynomial 18, [32, 5, 72, 24, 13, 78, 33], ⟨78, true, (155261/1000000)⟩⟩, ⟨.polynomial 19, [86, 79, 30, 12, 85, 80, 62], ⟨147, true, (189027/1000000)⟩⟩]
def state54 : List Endpoint := [⟨147, true, (189027/1000000)⟩, ⟨78, true, (155261/1000000)⟩, ⟨479, true, (159399/1000000)⟩, ⟨257, true, (189219/1000000)⟩, ⟨139, true, (61427/250000)⟩, ⟨256, true, (78079/500000)⟩, ⟨469, true, (207323/1000000)⟩, ⟨358, true, (20523/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 61, [75, 16, 90, 43, 12, 79, 36], ⟨15, true, (155481/1000000)⟩⟩, ⟨.polynomial 62, [76, 39, 20, 44, 53, 80, 63], ⟨369, true, (219257/1000000)⟩⟩, ⟨.polynomial 51, [50, 80, 78, 30, 25, 82, 67], ⟨347, true, (14281/125000)⟩⟩, ⟨.polynomial 24, [100, 13, 29, 89, 53, 0, 66], ⟨47, true, (3927/25000)⟩⟩, ⟨.polynomial 26, [99, 96, 9], ⟨25, true, (171079/500000)⟩⟩, ⟨.polynomial 27, [33, 1, 2], ⟨34, true, (486397/1000000)⟩⟩, ⟨.polynomial 69, [76, 28, 86], ⟨37, false, (178139/500000)⟩⟩, ⟨.polynomial 28, [100, 99, 16], ⟨45, true, (428191/1000000)⟩⟩]
def state55 : List Endpoint := [⟨45, true, (428191/1000000)⟩, ⟨37, false, (178139/500000)⟩, ⟨34, true, (486397/1000000)⟩, ⟨25, true, (171079/500000)⟩, ⟨47, true, (3927/25000)⟩, ⟨347, true, (14281/125000)⟩, ⟨369, true, (219257/1000000)⟩, ⟨15, true, (155481/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨45, true, (428191/1000000)⟩, ⟨37, false, (178139/500000)⟩, ⟨34, true, (486397/1000000)⟩, ⟨25, true, (171079/500000)⟩, ⟨47, true, (3927/25000)⟩, ⟨347, true, (14281/125000)⟩, ⟨369, true, (219257/1000000)⟩, ⟨15, true, (155481/1000000)⟩, ⟨147, true, (189027/1000000)⟩, ⟨78, true, (155261/1000000)⟩, ⟨479, true, (159399/1000000)⟩, ⟨257, true, (189219/1000000)⟩, ⟨139, true, (61427/250000)⟩, ⟨256, true, (78079/500000)⟩, ⟨469, true, (207323/1000000)⟩, ⟨358, true, (20523/200000)⟩, ⟨578, true, (29957/200000)⟩, ⟨456, true, (242191/1000000)⟩, ⟨579, true, (20389/100000)⟩, ⟨59, true, (145933/1000000)⟩, ⟨345, true, (63491/500000)⟩, ⟨38, true, (103669/1000000)⟩, ⟨36, true, (85883/500000)⟩, ⟨468, true, (85769/250000)⟩, ⟨129, true, (30839/100000)⟩, ⟨79, true, (172021/500000)⟩, ⟨57, true, (427217/1000000)⟩, ⟨57, false, (284213/500000)⟩, ⟨35, true, (738099/1000000)⟩, ⟨237, true, (83419/500000)⟩, ⟨37, true, (215069/1000000)⟩, ⟨478, true, (65499/500000)⟩, ⟨67, true, (52031/500000)⟩, ⟨567, true, (46031/200000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 34, 35, 36, 38, 42, 50, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 29, [68, 64, 14], ⟨49, true, (393323/1000000)⟩⟩, ⟨.polynomial 30, [5, 10, 32], ⟨48, true, (443339/1000000)⟩⟩, ⟨.polynomial 75, [28, 11, 18], ⟨58, true, (732263/1000000)⟩⟩, ⟨.polynomial 54, [32, 64, 8], ⟨234, true, (187043/500000)⟩⟩, ⟨.polynomial 32, [33, 15, 59], ⟨235, true, (449057/1000000)⟩⟩, ⟨.polynomial 33, [10, 57, 15], ⟨349, true, (366647/1000000)⟩⟩, ⟨.polynomial 34, [61, 58, 24], ⟨359, true, (38989/100000)⟩⟩, ⟨.polynomial 76, [40, 23, 56], ⟨568, true, (23647/50000)⟩⟩]
def state56 : List Endpoint := [⟨568, true, (23647/50000)⟩, ⟨359, true, (38989/100000)⟩, ⟨349, true, (366647/1000000)⟩, ⟨235, true, (449057/1000000)⟩, ⟨234, true, (187043/500000)⟩, ⟨58, true, (732263/1000000)⟩, ⟨48, true, (443339/1000000)⟩, ⟨49, true, (393323/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 70, [4], ⟨123, true, (187043/500000)⟩⟩, ⟨.polynomial 77, [29], ⟨135, false, (436509/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 23, 77, 80, 75, 34, 60], ⟨169, true, (122391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 70, 75, 81, 39, 6, 4], ⟨356, true, (92409/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [59, 71, 76, 82, 42, 41, 64], ⟨367, true, (127699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [60, 72, 77, 83, 39, 24, 31], ⟨567, true, (58493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [59, 2, 81, 36, 59], ⟨36, false, (6429/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [60, 70, 41, 45, 34, 8], ⟨579, true, (102761/500000)⟩⟩]
def state57 : List Endpoint := [⟨579, true, (102761/500000)⟩, ⟨36, false, (6429/20000)⟩, ⟨567, true, (58493/250000)⟩, ⟨367, true, (127699/1000000)⟩, ⟨356, true, (92409/200000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨135, false, (436509/500000)⟩, ⟨123, true, (187043/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 71, 42, 46, 81, 28, 66], ⟨179, true, (20929/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [61, 71, 83, 39, 42, 69, 0], ⟨679, true, (73873/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [60, 35, 85, 86, 20, 46], ⟨36, true, (172187/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [61, 36, 86, 87, 17, 16], ⟨68, true, (2583/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [62, 37, 87, 88, 92, 16, 15], ⟨236, true, (91297/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [48, 7, 53, 88, 69, 32], ⟨256, false, (414309/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [49, 8, 54, 89, 65, 15, 74], ⟨369, false, (230879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [63, 15, 3, 90, 68, 38], ⟨356, false, (121459/200000)⟩⟩]
def state58 : List Endpoint := [⟨356, false, (121459/200000)⟩, ⟨369, false, (230879/500000)⟩, ⟨256, false, (414309/1000000)⟩, ⟨236, true, (91297/500000)⟩, ⟨68, true, (2583/15625)⟩, ⟨36, true, (172187/1000000)⟩, ⟨679, true, (73873/500000)⟩, ⟨179, true, (20929/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [63, 29, 85, 53, 94, 5, 92], ⟨67, true, (52079/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 14, 84, 85, 21, 83, 19], ⟨346, true, (197607/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [63, 15, 85, 86, 87, 34, 36], ⟨467, true, (2397/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [63, 37, 79, 32, 18, 89, 51], ⟨127, true, (172983/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [4, 14, 15, 83, 85, 79, 51], ⟨478, true, (4103/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [64, 13, 81, 84, 101, 32, 98], ⟨27, true, (29349/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [64, 79, 46, 16, 58, 11, 51], ⟨37, true, (43189/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [65, 80, 47, 17, 26, 10, 94], ⟨237, true, (168429/1000000)⟩⟩]
def state59 : List Endpoint := [⟨237, true, (168429/1000000)⟩, ⟨37, true, (43189/200000)⟩, ⟨27, true, (29349/200000)⟩, ⟨478, true, (4103/31250)⟩, ⟨127, true, (172983/500000)⟩, ⟨467, true, (2397/20000)⟩, ⟨346, true, (197607/500000)⟩, ⟨67, true, (52079/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨237, true, (168429/1000000)⟩, ⟨37, true, (43189/200000)⟩, ⟨27, true, (29349/200000)⟩, ⟨478, true, (4103/31250)⟩, ⟨127, true, (172983/500000)⟩, ⟨467, true, (2397/20000)⟩, ⟨346, true, (197607/500000)⟩, ⟨67, true, (52079/500000)⟩, ⟨356, false, (121459/200000)⟩, ⟨369, false, (230879/500000)⟩, ⟨256, false, (414309/1000000)⟩, ⟨236, true, (91297/500000)⟩, ⟨679, true, (73873/500000)⟩, ⟨579, true, (102761/500000)⟩, ⟨36, false, (6429/20000)⟩, ⟨567, true, (58493/250000)⟩, ⟨367, true, (127699/1000000)⟩, ⟨356, true, (92409/200000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨135, false, (436509/500000)⟩, ⟨349, true, (366647/1000000)⟩, ⟨49, true, (393323/1000000)⟩, ⟨45, true, (428191/1000000)⟩, ⟨37, false, (178139/500000)⟩, ⟨25, true, (171079/500000)⟩, ⟨47, true, (3927/25000)⟩, ⟨347, true, (14281/125000)⟩, ⟨369, true, (219257/1000000)⟩, ⟨15, true, (155481/1000000)⟩, ⟨78, true, (155261/1000000)⟩, ⟨358, true, (20523/200000)⟩, ⟨578, true, (29957/200000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 21, 22, 26, 31, 32, 33, 35, 36, 37, 38, 39, 41, 47, 48, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 35, [7, 16], ⟨35, true, (738707/1000000)⟩⟩, ⟨.polynomial 37, [2, 26, 27], ⟨34, true, (487273/1000000)⟩⟩, ⟨.polynomial 39, [27, 31, 5], ⟨48, true, (443637/1000000)⟩⟩, ⟨.polynomial 56, [64, 10, 18], ⟨57, true, (43113/100000)⟩⟩, ⟨.polynomial 71, [0, 33, 35], ⟨58, true, (46011/62500)⟩⟩, ⟨.polynomial 41, [12, 63, 17], ⟨79, true, (43113/125000)⟩⟩, ⟨.polynomial 44, [60, 59, 24], ⟨129, true, (308391/1000000)⟩⟩, ⟨.polynomial 45, [57, 54, 20], ⟨359, true, (195761/500000)⟩⟩]
def state60 : List Endpoint := [⟨359, true, (195761/500000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨79, true, (43113/125000)⟩, ⟨58, true, (46011/62500)⟩, ⟨57, true, (43113/100000)⟩, ⟨48, true, (443637/1000000)⟩, ⟨34, true, (487273/1000000)⟩, ⟨35, true, (738707/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 46, [13, 11, 52], ⟨468, true, (172073/500000)⟩⟩, ⟨.polynomial 3, [7, 70, 8, 71, 47], ⟨36, true, (43099/250000)⟩⟩, ⟨.polynomial 5, [72, 5, 7, 71, 48], ⟨68, true, (10369/62500)⟩⟩, ⟨.polynomial 6, [77, 41, 10, 68, 45], ⟨38, true, (103909/1000000)⟩⟩, ⟨.polynomial 72, [11, 58, 34, 42, 48], ⟨345, true, (12851/100000)⟩⟩, ⟨.polynomial 7, [12, 58, 41, 5, 32], ⟨59, true, (7421/50000)⟩⟩, ⟨.polynomial 66, [10, 6, 0, 64, 55], ⟨579, true, (208329/1000000)⟩⟩, ⟨.polynomial 73, [37, 46, 11, 61, 51], ⟨457, true, (59459/500000)⟩⟩]
def state61 : List Endpoint := [⟨457, true, (59459/500000)⟩, ⟨579, true, (208329/1000000)⟩, ⟨59, true, (7421/50000)⟩, ⟨345, true, (12851/100000)⟩, ⟨38, true, (103909/1000000)⟩, ⟨68, true, (10369/62500)⟩, ⟨36, true, (43099/250000)⟩, ⟨468, true, (172073/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [78, 33, 77, 22, 30], ⟨456, true, (248017/1000000)⟩⟩, ⟨.polynomial 60, [13, 65, 46, 67, 40], ⟨578, true, (76533/500000)⟩⟩, ⟨.polynomial 12, [6, 64, 13, 70, 55], ⟨358, true, (103757/1000000)⟩⟩, ⟨.polynomial 74, [25, 5, 46, 41, 39, 80, 60], ⟨469, true, (106469/500000)⟩⟩, ⟨.polynomial 48, [19, 73, 12, 84, 6, 31, 59], ⟨256, true, (1969/12500)⟩⟩, ⟨.polynomial 14, [72, 74, 66, 32, 13, 75, 31], ⟨139, true, (247767/1000000)⟩⟩, ⟨.polynomial 49, [9, 24, 44, 22, 21, 77, 64], ⟨257, true, (47953/250000)⟩⟩, ⟨.polynomial 17, [48, 15, 17, 10, 44, 73, 64], ⟨479, true, (40617/250000)⟩⟩]
def state62 : List Endpoint := [⟨479, true, (40617/250000)⟩, ⟨257, true, (47953/250000)⟩, ⟨139, true, (247767/1000000)⟩, ⟨256, true, (1969/12500)⟩, ⟨469, true, (106469/500000)⟩, ⟨358, true, (103757/1000000)⟩, ⟨578, true, (76533/500000)⟩, ⟨456, true, (248017/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 18, [31, 5, 68, 23, 13, 74, 32], ⟨78, true, (6253/40000)⟩⟩, ⟨.polynomial 19, [81, 75, 29, 12, 80, 76, 59], ⟨147, true, (94941/500000)⟩⟩, ⟨.polynomial 61, [71, 16, 85, 43, 12, 75, 35], ⟨15, true, (157671/1000000)⟩⟩, ⟨.polynomial 51, [49, 75, 73, 28, 24, 77, 63], ⟨347, true, (115417/1000000)⟩⟩, ⟨.polynomial 24, [94, 12, 27, 83, 52, 0, 62], ⟨47, true, (158369/1000000)⟩⟩, ⟨.polynomial 52, [28, 47, 21, 89, 15, 78, 68], ⟨156, true, (33509/200000)⟩⟩, ⟨.polynomial 26, [94, 91, 9], ⟨25, true, (2147/6250)⟩⟩, ⟨.polynomial 27, [32, 2, 3], ⟨34, true, (489731/1000000)⟩⟩]
def state63 : List Endpoint := [⟨34, true, (489731/1000000)⟩, ⟨25, true, (2147/6250)⟩, ⟨156, true, (33509/200000)⟩, ⟨47, true, (158369/1000000)⟩, ⟨347, true, (115417/1000000)⟩, ⟨15, true, (157671/1000000)⟩, ⟨147, true, (94941/500000)⟩, ⟨78, true, (6253/40000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨34, true, (489731/1000000)⟩, ⟨25, true, (2147/6250)⟩, ⟨156, true, (33509/200000)⟩, ⟨47, true, (158369/1000000)⟩, ⟨347, true, (115417/1000000)⟩, ⟨15, true, (157671/1000000)⟩, ⟨147, true, (94941/500000)⟩, ⟨78, true, (6253/40000)⟩, ⟨479, true, (40617/250000)⟩, ⟨257, true, (47953/250000)⟩, ⟨139, true, (247767/1000000)⟩, ⟨256, true, (1969/12500)⟩, ⟨469, true, (106469/500000)⟩, ⟨358, true, (103757/1000000)⟩, ⟨578, true, (76533/500000)⟩, ⟨456, true, (248017/1000000)⟩, ⟨579, true, (208329/1000000)⟩, ⟨59, true, (7421/50000)⟩, ⟨345, true, (12851/100000)⟩, ⟨38, true, (103909/1000000)⟩, ⟨36, true, (43099/250000)⟩, ⟨468, true, (172073/500000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨79, true, (43113/125000)⟩, ⟨57, true, (43113/100000)⟩, ⟨237, true, (168429/1000000)⟩, ⟨37, true, (43189/200000)⟩, ⟨478, true, (4103/31250)⟩, ⟨67, true, (52079/500000)⟩, ⟨567, true, (58493/250000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 26, 28, 32, 33, 35, 39, 47, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 69, [26, 24, 49], ⟨35, true, (29603/40000)⟩⟩, ⟨.polynomial 69, [41, 25, 50], ⟨37, false, (70473/200000)⟩⟩, ⟨.polynomial 28, [62, 61, 17], ⟨45, true, (434017/1000000)⟩⟩, ⟨.polynomial 29, [63, 59, 15], ⟨49, true, (199469/500000)⟩⟩, ⟨.polynomial 30, [7, 11, 31], ⟨48, true, (44599/100000)⟩⟩, ⟨.polynomial 75, [40, 12, 19], ⟨57, false, (8861/15625)⟩⟩, ⟨.polynomial 75, [30, 13, 20], ⟨58, true, (740521/1000000)⟩⟩, ⟨.polynomial 54, [32, 61, 11], ⟨234, true, (188423/500000)⟩⟩]
def state64 : List Endpoint := [⟨234, true, (188423/500000)⟩, ⟨58, true, (740521/1000000)⟩, ⟨57, false, (8861/15625)⟩, ⟨48, true, (44599/100000)⟩, ⟨49, true, (199469/500000)⟩, ⟨45, true, (434017/1000000)⟩, ⟨37, false, (70473/200000)⟩, ⟨35, true, (29603/40000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 32, [33, 17, 57], ⟨235, true, (453241/1000000)⟩⟩, ⟨.polynomial 55, [20, 62, 11], ⟨125, true, (83613/200000)⟩⟩, ⟨.polynomial 34, [59, 56, 26], ⟨359, true, (394329/1000000)⟩⟩, ⟨.polynomial 76, [40, 25, 54], ⟨568, true, (240019/500000)⟩⟩, ⟨.polynomial 70, [4], ⟨123, true, (188423/500000)⟩⟩, ⟨.polynomial 77, [31], ⟨135, false, (87149/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 66, 70, 76, 13, 5, 3], ⟨356, true, (233001/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [57, 67, 71, 77, 41, 40, 61], ⟨367, true, (16017/125000)⟩⟩]
def state65 : List Endpoint := [⟨367, true, (16017/125000)⟩, ⟨356, true, (233001/500000)⟩, ⟨135, false, (87149/100000)⟩, ⟨123, true, (188423/500000)⟩, ⟨568, true, (240019/500000)⟩, ⟨359, true, (394329/1000000)⟩, ⟨125, true, (83613/200000)⟩, ⟨235, true, (453241/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [58, 68, 72, 78, 40, 25, 32], ⟨567, true, (1897/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [57, 66, 41, 43, 34, 6], ⟨579, true, (20971/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 67, 42, 44, 75, 28, 62], ⟨179, true, (84563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 67, 77, 39, 42, 65, 0], ⟨679, true, (148381/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [57, 35, 79, 80, 20, 19], ⟨36, true, (86467/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [58, 36, 80, 81, 16, 14], ⟨68, true, (83423/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [59, 37, 81, 82, 86, 14, 13], ⟨236, true, (183571/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [17, 6, 51, 82, 61, 12, 69], ⟨369, false, (91971/200000)⟩⟩]
def state66 : List Endpoint := [⟨369, false, (91971/200000)⟩, ⟨236, true, (183571/1000000)⟩, ⟨68, true, (83423/500000)⟩, ⟨36, true, (86467/500000)⟩, ⟨679, true, (148381/1000000)⟩, ⟨179, true, (84563/500000)⟩, ⟨579, true, (20971/100000)⟩, ⟨567, true, (1897/8000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [59, 12, 2, 83, 59], ⟨68, false, (303457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [60, 13, 3, 84, 65, 38], ⟨356, false, (605639/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [61, 14, 4, 85, 61], ⟨568, false, (616649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [61, 31, 81, 52, 89, 6, 87], ⟨67, true, (104263/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [60, 58, 80, 81, 82, 34, 36], ⟨467, true, (120499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [3, 12, 13, 78, 80, 74, 50], ⟨478, true, (26313/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [61, 12, 76, 79, 94, 31, 91], ⟨27, true, (146913/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [4, 74, 45, 14, 30, 10, 50], ⟨37, true, (43397/200000)⟩⟩]
def state67 : List Endpoint := [⟨37, true, (43397/200000)⟩, ⟨27, true, (146913/1000000)⟩, ⟨478, true, (26313/200000)⟩, ⟨467, true, (120499/1000000)⟩, ⟨67, true, (104263/1000000)⟩, ⟨568, false, (616649/1000000)⟩, ⟨356, false, (605639/1000000)⟩, ⟨68, false, (303457/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨37, true, (43397/200000)⟩, ⟨27, true, (146913/1000000)⟩, ⟨478, true, (26313/200000)⟩, ⟨467, true, (120499/1000000)⟩, ⟨67, true, (104263/1000000)⟩, ⟨568, false, (616649/1000000)⟩, ⟨356, false, (605639/1000000)⟩, ⟨68, false, (303457/1000000)⟩, ⟨369, false, (91971/200000)⟩, ⟨236, true, (183571/1000000)⟩, ⟨679, true, (148381/1000000)⟩, ⟨579, true, (20971/100000)⟩, ⟨567, true, (1897/8000)⟩, ⟨356, true, (233001/500000)⟩, ⟨135, false, (87149/100000)⟩, ⟨123, true, (188423/500000)⟩, ⟨125, true, (83613/200000)⟩, ⟨235, true, (453241/1000000)⟩, ⟨49, true, (199469/500000)⟩, ⟨45, true, (434017/1000000)⟩, ⟨37, false, (70473/200000)⟩, ⟨25, true, (2147/6250)⟩, ⟨47, true, (158369/1000000)⟩, ⟨347, true, (115417/1000000)⟩, ⟨15, true, (157671/1000000)⟩, ⟨78, true, (6253/40000)⟩, ⟨358, true, (103757/1000000)⟩, ⟨578, true, (76533/500000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨57, true, (43113/100000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 17, 18, 19, 22, 23, 28, 29, 30, 33, 35, 36, 37, 39, 45, 46, 54, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [5, 42, 27, 12, 17, 9, 54], ⟨237, true, (169811/1000000)⟩⟩, ⟨.polynomial 37, [1, 23, 24], ⟨34, true, (490771/1000000)⟩⟩, ⟨.polynomial 1, [2, 31, 50], ⟨35, true, (148223/200000)⟩⟩, ⟨.polynomial 39, [25, 28, 5], ⟨48, true, (446259/1000000)⟩⟩, ⟨.polynomial 56, [62, 8, 16], ⟨57, true, (108597/250000)⟩⟩, ⟨.polynomial 71, [0, 30, 32], ⟨58, true, (743779/1000000)⟩⟩, ⟨.polynomial 41, [10, 61, 16], ⟨79, true, (86411/250000)⟩⟩, ⟨.polynomial 45, [55, 52, 18], ⟨359, true, (39571/100000)⟩⟩]
def state68 : List Endpoint := [⟨359, true, (39571/100000)⟩, ⟨79, true, (86411/250000)⟩, ⟨58, true, (743779/1000000)⟩, ⟨57, true, (108597/250000)⟩, ⟨48, true, (446259/1000000)⟩, ⟨35, true, (148223/200000)⟩, ⟨34, true, (490771/1000000)⟩, ⟨237, true, (169811/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 46, [11, 10, 50], ⟨468, true, (43133/125000)⟩⟩, ⟨.polynomial 78, [21, 36, 51], ⟨568, true, (483191/1000000)⟩⟩, ⟨.polynomial 3, [8, 68, 7, 69, 47], ⟨36, true, (86613/500000)⟩⟩, ⟨.polynomial 5, [70, 5, 7, 69, 48], ⟨68, true, (83671/500000)⟩⟩, ⟨.polynomial 6, [75, 38, 9, 66, 45], ⟨38, true, (26087/250000)⟩⟩, ⟨.polynomial 72, [10, 57, 32, 39, 48], ⟨345, true, (130013/1000000)⟩⟩, ⟨.polynomial 7, [11, 57, 38, 6, 28], ⟨59, true, (150679/1000000)⟩⟩, ⟨.polynomial 66, [10, 7, 0, 63, 54], ⟨579, true, (2121/10000)⟩⟩]
def state69 : List Endpoint := [⟨579, true, (2121/10000)⟩, ⟨59, true, (150679/1000000)⟩, ⟨345, true, (130013/1000000)⟩, ⟨38, true, (26087/250000)⟩, ⟨68, true, (83671/500000)⟩, ⟨36, true, (86613/500000)⟩, ⟨568, true, (483191/1000000)⟩, ⟨468, true, (43133/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 73, [35, 43, 11, 60, 51], ⟨457, true, (30471/250000)⟩⟩, ⟨.polynomial 79, [76, 7, 75, 8, 24], ⟨456, true, (126917/500000)⟩⟩, ⟨.polynomial 60, [13, 64, 43, 66, 38], ⟨578, true, (155907/1000000)⟩⟩, ⟨.polynomial 12, [6, 63, 13, 69, 55], ⟨358, true, (419/4000)⟩⟩, ⟨.polynomial 48, [17, 71, 12, 81, 5, 29, 58], ⟨256, true, (79459/500000)⟩⟩, ⟨.polynomial 49, [7, 22, 40, 20, 18, 74, 61], ⟨257, true, (194271/1000000)⟩⟩, ⟨.polynomial 17, [44, 14, 15, 8, 40, 70, 61], ⟨479, true, (82549/500000)⟩⟩, ⟨.polynomial 18, [27, 3, 65, 20, 11, 71, 29], ⟨78, true, (39383/250000)⟩⟩]
def state70 : List Endpoint := [⟨78, true, (39383/250000)⟩, ⟨479, true, (82549/500000)⟩, ⟨257, true, (194271/1000000)⟩, ⟨256, true, (79459/500000)⟩, ⟨358, true, (419/4000)⟩, ⟨578, true, (155907/1000000)⟩, ⟨456, true, (126917/500000)⟩, ⟨457, true, (30471/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 61, [67, 13, 80, 37, 9, 71, 32], ⟨15, true, (39937/250000)⟩⟩, ⟨.polynomial 51, [44, 71, 69, 25, 21, 73, 60], ⟨347, true, (14553/125000)⟩⟩, ⟨.polynomial 24, [89, 9, 23, 79, 47, 0, 59], ⟨47, true, (1597/10000)⟩⟩, ⟨.polynomial 80, [76, 80, 43, 1, 42, 10, 60], ⟨147, true, (191057/1000000)⟩⟩, ⟨.polynomial 26, [89, 86, 7], ⟨25, true, (172459/500000)⟩⟩, ⟨.polynomial 27, [29, 2, 3], ⟨34, true, (493109/1000000)⟩⟩, ⟨.polynomial 69, [30, 25, 78], ⟨35, true, (744373/1000000)⟩⟩, ⟨.polynomial 69, [70, 26, 79], ⟨37, false, (349107/1000000)⟩⟩]
def state71 : List Endpoint := [⟨37, false, (349107/1000000)⟩, ⟨35, true, (744373/1000000)⟩, ⟨34, true, (493109/1000000)⟩, ⟨25, true, (172459/500000)⟩, ⟨147, true, (191057/1000000)⟩, ⟨47, true, (1597/10000)⟩, ⟨347, true, (14553/125000)⟩, ⟨15, true, (39937/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨37, false, (349107/1000000)⟩, ⟨35, true, (744373/1000000)⟩, ⟨34, true, (493109/1000000)⟩, ⟨25, true, (172459/500000)⟩, ⟨147, true, (191057/1000000)⟩, ⟨47, true, (1597/10000)⟩, ⟨347, true, (14553/125000)⟩, ⟨15, true, (39937/250000)⟩, ⟨78, true, (39383/250000)⟩, ⟨479, true, (82549/500000)⟩, ⟨257, true, (194271/1000000)⟩, ⟨358, true, (419/4000)⟩, ⟨578, true, (155907/1000000)⟩, ⟨456, true, (126917/500000)⟩, ⟨579, true, (2121/10000)⟩, ⟨59, true, (150679/1000000)⟩, ⟨345, true, (130013/1000000)⟩, ⟨38, true, (26087/250000)⟩, ⟨468, true, (43133/125000)⟩, ⟨57, true, (108597/250000)⟩, ⟨237, true, (169811/1000000)⟩, ⟨37, true, (43397/200000)⟩, ⟨478, true, (26313/200000)⟩, ⟨567, true, (1897/8000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨169, true, (122391/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 23, 27, 31, 32, 34, 44, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 28, [51, 50, 13], ⟨45, true, (219917/500000)⟩⟩, ⟨.polynomial 30, [6, 9, 23], ⟨48, true, (448797/1000000)⟩⟩, ⟨.polynomial 75, [21, 10, 14], ⟨58, true, (747827/1000000)⟩⟩, ⟨.polynomial 54, [23, 49, 9], ⟨234, true, (75847/200000)⟩⟩, ⟨.polynomial 32, [24, 14, 46], ⟨235, true, (228541/500000)⟩⟩, ⟨.polynomial 34, [47, 44, 19], ⟨359, true, (3981/10000)⟩⟩, ⟨.polynomial 76, [29, 18, 42], ⟨568, true, (30377/62500)⟩⟩, ⟨.polynomial 77, [23], ⟨135, false, (869987/1000000)⟩⟩]
def state72 : List Endpoint := [⟨135, false, (869987/1000000)⟩, ⟨568, true, (30377/62500)⟩, ⟨359, true, (3981/10000)⟩, ⟨235, true, (228541/500000)⟩, ⟨234, true, (75847/200000)⟩, ⟨58, true, (747827/1000000)⟩, ⟨48, true, (448797/1000000)⟩, ⟨45, true, (219917/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [43, 52, 56, 61, 29, 28, 47], ⟨367, true, (25713/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [44, 53, 57, 62, 28, 19, 23], ⟨567, true, (119979/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [43, 52, 29, 31, 25, 4], ⟨579, true, (53321/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [43, 24, 61, 62, 13, 12], ⟨36, true, (174013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [44, 25, 62, 63, 10, 9], ⟨68, true, (42067/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [45, 26, 63, 64, 68, 9, 8], ⟨236, true, (184447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [44, 7, 1, 64, 44], ⟨68, false, (297463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [45, 8, 2, 65, 48, 26], ⟨356, false, (37757/62500)⟩⟩]
def state73 : List Endpoint := [⟨356, false, (37757/62500)⟩, ⟨68, false, (297463/1000000)⟩, ⟨236, true, (184447/1000000)⟩, ⟨68, true, (42067/250000)⟩, ⟨36, true, (174013/1000000)⟩, ⟨579, true, (53321/250000)⟩, ⟨567, true, (119979/500000)⟩, ⟨367, true, (25713/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [46, 9, 3, 66, 46], ⟨568, false, (615227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [46, 23, 63, 37, 70, 5, 68], ⟨67, true, (20883/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [45, 43, 62, 63, 64, 22, 27], ⟨467, true, (15141/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [3, 9, 10, 61, 62, 57, 37], ⟨478, true, (131803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [46, 9, 59, 62, 75, 23, 72], ⟨27, true, (73543/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [4, 57, 33, 11, 22, 9, 38], ⟨37, true, (7/32)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [5, 58, 34, 12, 17, 8, 69], ⟨237, true, (171209/1000000)⟩⟩, ⟨.polynomial 37, [1, 28, 29], ⟨34, true, (247437/500000)⟩⟩]
def state74 : List Endpoint := [⟨34, true, (247437/500000)⟩, ⟨237, true, (171209/1000000)⟩, ⟨37, true, (7/32)⟩, ⟨27, true, (73543/500000)⟩, ⟨478, true, (131803/1000000)⟩, ⟨467, true, (15141/125000)⟩, ⟨67, true, (20883/200000)⟩, ⟨568, false, (615227/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨34, true, (247437/500000)⟩, ⟨237, true, (171209/1000000)⟩, ⟨37, true, (7/32)⟩, ⟨27, true, (73543/500000)⟩, ⟨478, true, (131803/1000000)⟩, ⟨467, true, (15141/125000)⟩, ⟨67, true, (20883/200000)⟩, ⟨356, false, (37757/62500)⟩, ⟨68, false, (297463/1000000)⟩, ⟨579, true, (53321/250000)⟩, ⟨567, true, (119979/500000)⟩, ⟨135, false, (869987/1000000)⟩, ⟨45, true, (219917/500000)⟩, ⟨37, false, (349107/1000000)⟩, ⟨25, true, (172459/500000)⟩, ⟨47, true, (1597/10000)⟩, ⟨15, true, (39937/250000)⟩, ⟨78, true, (39383/250000)⟩, ⟨358, true, (419/4000)⟩, ⟨578, true, (155907/1000000)⟩, ⟨57, true, (108597/250000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 8, 9, 13, 14, 16, 23, 24, 27, 29, 31, 32, 35, 36, 43, 48, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 1, [2, 20, 35], ⟨35, true, (373069/500000)⟩⟩, ⟨.polynomial 39, [16, 18, 5], ⟨48, true, (89807/200000)⟩⟩, ⟨.polynomial 56, [45, 8, 12], ⟨57, true, (437373/1000000)⟩⟩, ⟨.polynomial 71, [0, 20, 22], ⟨58, true, (187703/250000)⟩⟩, ⟨.polynomial 45, [39, 36, 13], ⟨359, true, (99821/250000)⟩⟩, ⟨.polynomial 46, [10, 9, 34], ⟨468, true, (345931/1000000)⟩⟩, ⟨.polynomial 78, [16, 25, 35], ⟨568, true, (97773/200000)⟩⟩, ⟨.polynomial 3, [7, 50, 6, 51, 32], ⟨36, true, (17451/100000)⟩⟩]
def state75 : List Endpoint := [⟨36, true, (17451/100000)⟩, ⟨568, true, (97773/200000)⟩, ⟨468, true, (345931/1000000)⟩, ⟨359, true, (99821/250000)⟩, ⟨58, true, (187703/250000)⟩, ⟨57, true, (437373/1000000)⟩, ⟨48, true, (89807/200000)⟩, ⟨35, true, (373069/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 5, [52, 4, 6, 51, 33], ⟨68, true, (168721/1000000)⟩⟩, ⟨.polynomial 6, [56, 27, 8, 49, 31], ⟨38, true, (105091/1000000)⟩⟩, ⟨.polynomial 72, [9, 41, 22, 28, 33], ⟨345, true, (131733/1000000)⟩⟩, ⟨.polynomial 7, [10, 41, 27, 6, 22], ⟨59, true, (153077/1000000)⟩⟩, ⟨.polynomial 66, [9, 7, 0, 47, 38], ⟨579, true, (107743/500000)⟩⟩, ⟨.polynomial 73, [25, 32, 10, 44, 36], ⟨457, true, (124643/1000000)⟩⟩, ⟨.polynomial 79, [58, 7, 57, 8, 22], ⟨456, true, (260993/1000000)⟩⟩, ⟨.polynomial 60, [12, 48, 32, 50, 28], ⟨578, true, (158479/1000000)⟩⟩]
def state76 : List Endpoint := [⟨578, true, (158479/1000000)⟩, ⟨456, true, (260993/1000000)⟩, ⟨457, true, (124643/1000000)⟩, ⟨579, true, (107743/500000)⟩, ⟨59, true, (153077/1000000)⟩, ⟨345, true, (131733/1000000)⟩, ⟨38, true, (105091/1000000)⟩, ⟨68, true, (168721/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 12, [6, 47, 12, 52, 40], ⟨358, true, (10571/100000)⟩⟩, ⟨.polynomial 49, [6, 20, 29, 18, 16, 56, 44], ⟨257, true, (197089/1000000)⟩⟩, ⟨.polynomial 18, [24, 1, 47, 17, 9, 53, 25], ⟨78, true, (39777/250000)⟩⟩, ⟨.polynomial 51, [31, 52, 50, 21, 17, 54, 42], ⟨347, true, (117523/1000000)⟩⟩, ⟨.polynomial 24, [67, 6, 19, 59, 34, 0, 42], ⟨47, true, (161381/1000000)⟩⟩, ⟨.polynomial 69, [23, 18, 56], ⟨35, true, (749123/1000000)⟩⟩, ⟨.polynomial 53, [14, 64, 56], ⟨13, true, (36051/100000)⟩⟩, ⟨.polynomial 30, [2, 4, 27], ⟨48, true, (113073/250000)⟩⟩]
def state77 : List Endpoint := [⟨48, true, (113073/250000)⟩, ⟨13, true, (36051/100000)⟩, ⟨35, true, (749123/1000000)⟩, ⟨47, true, (161381/1000000)⟩, ⟨347, true, (117523/1000000)⟩, ⟨78, true, (39777/250000)⟩, ⟨257, true, (197089/1000000)⟩, ⟨358, true, (10571/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨48, true, (113073/250000)⟩, ⟨13, true, (36051/100000)⟩, ⟨35, true, (749123/1000000)⟩, ⟨347, true, (117523/1000000)⟩, ⟨78, true, (39777/250000)⟩, ⟨257, true, (197089/1000000)⟩, ⟨358, true, (10571/100000)⟩, ⟨578, true, (158479/1000000)⟩, ⟨456, true, (260993/1000000)⟩, ⟨579, true, (107743/500000)⟩, ⟨468, true, (345931/1000000)⟩, ⟨57, true, (437373/1000000)⟩, ⟨237, true, (171209/1000000)⟩, ⟨37, true, (7/32)⟩, ⟨67, true, (20883/200000)⟩, ⟨567, true, (119979/500000)⟩, ⟨129, true, (308391/1000000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (5775691748963/11000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 18, 21, 25, 26, 30, 34, 45, 47, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 75, [17, 4, 7], ⟨57, false, (139727/250000)⟩⟩, ⟨.polynomial 75, [12, 5, 8], ⟨58, true, (9437/12500)⟩⟩, ⟨.polynomial 75, [13, 19, 6], ⟨578, false, (140007/500000)⟩⟩, ⟨.polynomial 54, [15, 33, 6], ⟨234, true, (95433/250000)⟩⟩, ⟨.polynomial 32, [16, 9, 30], ⟨235, true, (230649/500000)⟩⟩, ⟨.polynomial 34, [31, 29, 14], ⟨359, true, (200743/500000)⟩⟩, ⟨.polynomial 76, [21, 13, 27], ⟨568, true, (491437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [27, 35, 39, 43, 20, 19, 31], ⟨367, true, (1033/8000)⟩⟩]
def state78 : List Endpoint := [⟨367, true, (1033/8000)⟩, ⟨568, true, (491437/1000000)⟩, ⟨359, true, (200743/500000)⟩, ⟨235, true, (230649/500000)⟩, ⟨234, true, (95433/250000)⟩, ⟨578, false, (140007/500000)⟩, ⟨58, true, (9437/12500)⟩, ⟨57, false, (139727/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [28, 36, 40, 44, 19, 13, 17], ⟨567, true, (242907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [27, 17, 43, 44, 9, 7], ⟨68, true, (84881/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [28, 18, 44, 45, 48, 6, 5], ⟨236, true, (185391/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [10, 2, 25, 45, 28, 8], ⟨568, false, (76687/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [29, 5, 2, 46, 31, 18], ⟨356, false, (150629/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [0, 4, 5, 39, 40, 36, 23], ⟨478, true, (3301/25000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [2, 35, 21, 5, 9, 3, 45], ⟨237, true, (21587/125000)⟩⟩]
def state79 : List Endpoint := [⟨237, true, (21587/125000)⟩, ⟨478, true, (3301/25000)⟩, ⟨356, false, (150629/250000)⟩, ⟨568, false, (76687/125000)⟩, ⟨236, true, (185391/1000000)⟩, ⟨68, true, (84881/500000)⟩, ⟨567, true, (242907/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-749123/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-36051/100000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-113073/250000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-9437/12500),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-95433/250000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-230649/500000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-308391/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-200743/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-84881/500000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-21587/125000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-3301/25000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-39777/250000),[])]
def factor15 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-437373/1000000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (749123/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((749123/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (36051/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((36051/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (113073/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((113073/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (9437/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((9437/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (95433/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((95433/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (230649/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((230649/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (308391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((308391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (200743/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((200743/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (84881/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((84881/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (21587/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((21587/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (3301/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((3301/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (39777/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((39777/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (437373/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((437373/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124791/1000000),(220893/500000)), ((127411/1000000),(411399/1000000)), ((649631/1000000),(872593/1000000)), ((288423/500000),(854709/1000000)), ((288423/500000),(872593/1000000)), ((288423/500000),(854709/1000000)), ((15941/125000),(88921/250000)), ((147267/500000),(124673/200000)), ((26833/50000),(389831/500000)), ((283883/1000000),(533251/1000000)), ((107063/125000),1), ((124791/1000000),(66729/200000)), ((116251/500000),(471211/1000000)), ((397689/500000),1)]

def box0 : Box := [((31/251),(93037/200000)), ((31/251),(440973/1000000)), ((4889/8000),(220/251)), ((575797/1000000),(220/251)), ((529671/1000000),(220/251)), ((106963/200000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((851659/1000000),1), ((31/251),(176479/500000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(4889/8000)⟩, ⟨1,0,false,(93037/200000)⟩, ⟨1,5,true,(106963/200000)⟩, ⟨2,3,true,(575797/1000000)⟩, ⟨2,11,false,(424203/1000000)⟩, ⟨3,10,true,(851659/1000000)⟩, ⟨3,11,false,(176479/500000)⟩, ⟨4,1,false,(440973/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(93037/200000)), ((31/251),(415197/1000000)), ((4889/8000),(220/251)), ((575797/1000000),(220/251)), ((529671/1000000),(220/251)), ((106963/200000),(171861/200000)), ((126393/1000000),(62033/125000)), ((266669/1000000),(629287/1000000)), ((413201/1000000),(220/251)), ((183591/1000000),(161721/250000)), ((851659/1000000),1), ((31/251),(176479/500000)), ((21549/100000),(475009/1000000)), ((755287/1000000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(415197/1000000)⟩, ⟨6,12,true,(21549/100000)⟩, ⟨7,12,false,(475009/1000000)⟩, ⟨8,5,false,(171861/200000)⟩, ⟨8,13,true,(755287/1000000)⟩, ⟨9,6,true,(126393/1000000)⟩, ⟨10,6,false,(62033/125000)⟩, ⟨10,7,false,(629287/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(93037/200000)), ((31/251),(415197/1000000)), ((4889/8000),(220/251)), ((575797/1000000),(220/251)), ((529671/1000000),(220/251)), ((106963/200000),(171861/200000)), ((126393/1000000),(89959/250000)), ((293267/1000000),(629287/1000000)), ((512223/1000000),(156699/200000)), ((282613/1000000),(148759/250000)), ((851659/1000000),1), ((31/251),(176479/500000)), ((21549/100000),(475009/1000000)), ((755287/1000000),1)]
def cutGroup2 : List Cut := [⟨11,7,true,(293267/1000000)⟩, ⟨12,9,true,(229347/1000000)⟩, ⟨13,8,false,(412323/500000)⟩, ⟨14,9,true,(282613/1000000)⟩, ⟨15,8,true,(512223/1000000)⟩, ⟨15,9,false,(148759/250000)⟩, ⟨16,6,false,(89959/250000)⟩, ⟨17,8,false,(156699/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(93037/200000)), ((31/251),(415197/1000000)), ((4889/8000),(873607/1000000)), ((575797/1000000),(13417/15625)), ((529671/1000000),(873607/1000000)), ((575797/1000000),(13417/15625)), ((126393/1000000),(89959/250000)), ((293267/1000000),(629287/1000000)), ((51859/100000),(156699/200000)), ((282613/1000000),(594281/1000000)), ((851659/1000000),1), ((31/251),(176479/500000)), ((21549/100000),(475009/1000000)), ((755287/1000000),1)]
def cutGroup3 : List Cut := [⟨18,8,true,(51859/100000)⟩, ⟨18,9,false,(594281/1000000)⟩, ⟨19,3,false,(171861/200000)⟩, ⟨19,5,true,(575797/1000000)⟩, ⟨20,2,false,(873607/1000000)⟩, ⟨21,4,false,(873607/1000000)⟩, ⟨22,3,false,(13417/15625)⟩, ⟨23,5,false,(13417/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124479/1000000),(22301/50000)), ((63333/500000),(415197/1000000)), ((320423/500000),(873607/1000000)), ((575797/1000000),(13417/15625)), ((575797/1000000),(873607/1000000)), ((575797/1000000),(13417/15625)), ((126393/1000000),(89959/250000)), ((293267/1000000),(629287/1000000)), ((51859/100000),(156699/200000)), ((282613/1000000),(594281/1000000)), ((854199/1000000),1), ((31/251),(333861/1000000)), ((21549/100000),(475009/1000000)), ((755287/1000000),1)]
def cutGroup4 : List Cut := [⟨24,1,true,(126499/1000000)⟩, ⟨25,4,true,(575797/1000000)⟩, ⟨26,0,true,(124479/1000000)⟩, ⟨27,1,true,(63333/500000)⟩, ⟨0,2,true,(320423/500000)⟩, ⟨1,0,false,(22301/50000)⟩, ⟨3,10,true,(854199/1000000)⟩, ⟨3,11,false,(333861/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124479/1000000),(22301/50000)), ((63333/500000),(412309/1000000)), ((320423/500000),(873329/1000000)), ((575797/1000000),(13417/15625)), ((575797/1000000),(873607/1000000)), ((575797/1000000),(85509/100000)), ((12729/100000),(89959/250000)), ((293267/1000000),(629287/1000000)), ((51859/100000),(156699/200000)), ((282613/1000000),(594281/1000000)), ((854199/1000000),1), ((124507/1000000),(333861/1000000)), ((28979/125000),(472121/1000000)), ((99353/125000),1)]
def cutGroup5 : List Cut := [⟨28,11,true,(124507/1000000)⟩, ⟨5,1,false,(412309/1000000)⟩, ⟨6,12,true,(28979/125000)⟩, ⟨29,2,false,(873329/1000000)⟩, ⟨7,12,false,(472121/1000000)⟩, ⟨8,5,false,(85509/100000)⟩, ⟨8,13,true,(99353/125000)⟩, ⟨9,6,true,(12729/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124479/1000000),(22301/50000)), ((63333/500000),(412309/1000000)), ((320423/500000),(873329/1000000)), ((575797/1000000),(13417/15625)), ((575797/1000000),(873607/1000000)), ((575797/1000000),(85509/100000)), ((12729/100000),(35663/100000)), ((73561/250000),(62397/100000)), ((533381/1000000),(780479/1000000)), ((283601/1000000),(269663/500000)), ((854199/1000000),1), ((124507/1000000),(333861/1000000)), ((28979/125000),(472121/1000000)), ((99353/125000),1)]
def cutGroup6 : List Cut := [⟨10,7,false,(62397/100000)⟩, ⟨11,7,true,(73561/250000)⟩, ⟨14,9,true,(283601/1000000)⟩, ⟨15,8,true,(32713/62500)⟩, ⟨15,9,false,(269663/500000)⟩, ⟨16,6,false,(35663/100000)⟩, ⟨17,8,false,(780479/1000000)⟩, ⟨18,8,true,(533381/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62277/500000),(22301/50000)), ((63333/500000),(412309/1000000)), ((320423/500000),(872697/1000000)), ((575797/1000000),(213721/250000)), ((575797/1000000),(872697/1000000)), ((575797/1000000),(213721/250000)), ((12729/100000),(35663/100000)), ((73561/250000),(62397/100000)), ((533381/1000000),(780479/1000000)), ((283601/1000000),(269663/500000)), ((854199/1000000),1), ((62277/500000),(333861/1000000)), ((28979/125000),(472121/1000000)), ((99353/125000),1)]
def cutGroup7 : List Cut := [⟨19,3,false,(85509/100000)⟩, ⟨30,4,false,(873329/1000000)⟩, ⟨31,0,true,(62277/500000)⟩, ⟨32,11,true,(62277/500000)⟩, ⟨20,2,false,(872697/1000000)⟩, ⟨21,4,false,(872697/1000000)⟩, ⟨22,3,false,(213721/250000)⟩, ⟨23,5,false,(213721/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31193/250000),(220893/500000)), ((127377/1000000),(412309/1000000)), ((649631/1000000),(872697/1000000)), ((288423/500000),(213721/250000)), ((575797/1000000),(872697/1000000)), ((575797/1000000),(213721/250000)), ((12729/100000),(35663/100000)), ((73561/250000),(62397/100000)), ((533381/1000000),(780479/1000000)), ((283601/1000000),(269663/500000)), ((107063/125000),1), ((62277/500000),(66729/200000)), ((28979/125000),(472121/1000000)), ((99353/125000),1)]
def cutGroup8 : List Cut := [⟨24,1,true,(127339/1000000)⟩, ⟨26,0,true,(31193/250000)⟩, ⟨27,1,true,(127377/1000000)⟩, ⟨0,2,true,(649631/1000000)⟩, ⟨1,0,false,(220893/500000)⟩, ⟨2,3,true,(288423/500000)⟩, ⟨3,10,true,(107063/125000)⟩, ⟨3,11,false,(66729/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((31193/250000),(220893/500000)), ((127377/1000000),(411399/1000000)), ((649631/1000000),(436311/500000)), ((288423/500000),(213721/250000)), ((575797/1000000),(872697/1000000)), ((575797/1000000),(213683/250000)), ((31851/250000),(35663/100000)), ((73561/250000),(62397/100000)), ((533381/1000000),(780479/1000000)), ((283601/1000000),(269663/500000)), ((107063/125000),1), ((62389/500000),(66729/200000)), ((116251/500000),(471211/1000000)), ((397689/500000),1)]
def cutGroup9 : List Cut := [⟨28,11,true,(62389/500000)⟩, ⟨5,1,false,(411399/1000000)⟩, ⟨6,12,true,(116251/500000)⟩, ⟨29,2,false,(436311/500000)⟩, ⟨7,12,false,(471211/1000000)⟩, ⟨8,5,false,(213683/250000)⟩, ⟨8,13,true,(397689/500000)⟩, ⟨9,6,true,(31851/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((31193/250000),(220893/500000)), ((127377/1000000),(411399/1000000)), ((649631/1000000),(436311/500000)), ((288423/500000),(213721/250000)), ((575797/1000000),(872697/1000000)), ((575797/1000000),(213683/250000)), ((15941/125000),(88921/250000)), ((147267/500000),(124673/200000)), ((26833/50000),(389831/500000)), ((283883/1000000),(533251/1000000)), ((107063/125000),1), ((62389/500000),(66729/200000)), ((116251/500000),(471211/1000000)), ((397689/500000),1)]
def cutGroup10 : List Cut := [⟨10,7,false,(124673/200000)⟩, ⟨11,7,true,(147267/500000)⟩, ⟨14,9,true,(283883/1000000)⟩, ⟨15,9,false,(533251/1000000)⟩, ⟨33,6,true,(15941/125000)⟩, ⟨16,6,false,(88921/250000)⟩, ⟨17,8,false,(389831/500000)⟩, ⟨18,8,true,(26833/50000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((124791/1000000),(220893/500000)), ((127377/1000000),(411399/1000000)), ((649631/1000000),(872593/1000000)), ((288423/500000),(854709/1000000)), ((575797/1000000),(872593/1000000)), ((288423/500000),(213683/250000)), ((15941/125000),(88921/250000)), ((147267/500000),(124673/200000)), ((26833/50000),(389831/500000)), ((283883/1000000),(533251/1000000)), ((107063/125000),1), ((124791/1000000),(66729/200000)), ((116251/500000),(471211/1000000)), ((397689/500000),1)]
def cutGroup11 : List Cut := [⟨19,3,false,(213683/250000)⟩, ⟨19,5,true,(288423/500000)⟩, ⟨30,4,false,(436311/500000)⟩, ⟨31,0,true,(124791/1000000)⟩, ⟨32,11,true,(124791/1000000)⟩, ⟨20,2,false,(872593/1000000)⟩, ⟨21,4,false,(872593/1000000)⟩, ⟨22,3,false,(854709/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨23,5,false,(854709/1000000)⟩, ⟨24,1,true,(127411/1000000)⟩, ⟨25,4,true,(288423/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,0) true, Bracket.fact (5,7,2) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-99303822281/1000000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-2831758129/25000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-29331873721/200000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-61900140969/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-189045489123/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-27610257327/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1330397097/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-33867517423/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-9943015139/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((26224642119/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-8820940773/125000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-71203460271/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-12635069767/50000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((23488148351/500000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-386440753/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht15 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨139, false, (160264349707/250000000000)⟩, ⟨359, false, (640091/1000000)⟩, ⟨135, false, (872593/1000000)⟩, ⟨349, false, (706892910461/1000000000000)⟩, ⟨134, false, (854709/1000000)⟩, ⟨129, false, (115630213677/250000000000)⟩, ⟨125, false, (402792831273/500000000000)⟩, ⟨249, false, (405983838507/500000000000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨124, false, (854709/1000000)⟩, ⟨123, false, (318456881019/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨48, false, (364959/500000)⟩, ⟨14, false, (364959/500000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨39, false, (411252069419/500000000000)⟩, ⟨37, false, (226857068711/500000000000)⟩, ⟨13, false, (318460668687/500000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨25, false, (153787013121/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (30772040241/250000000000)⟩, ⟨145, true, (145291/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (29389947327/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (117484201087/200000000000)⟩, ⟨349, true, (166436163009/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (288423/500000)⟩, ⟨345, true, (127407/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (200094569721/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (288423/500000)⟩, ⟨245, true, (97207168727/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (101783858109/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (83691988341/200000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (36477555921/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (160264349707/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((160264349707/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (640091/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((640091/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (872593/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((872593/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (706892910461/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((706892910461/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (854709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((854709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (115630213677/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((115630213677/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (402792831273/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((402792831273/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (405983838507/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((405983838507/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (318459208851/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((318459208851/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (854709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((854709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (318456881019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((318456881019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (372591/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((372591/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (318456881019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((318456881019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875209/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875209/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (364959/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((364959/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (364959/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((364959/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (61444288147/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((61444288147/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (411252069419/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((411252069419/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (226857068711/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((226857068711/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (318460668687/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((318460668687/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (872593/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((872593/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (802099719339/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((802099719339/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (54727888029/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((54727888029/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (153787013121/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((153787013121/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (30772040241/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-30772040241/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (145291/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-145291/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (29389947327/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-29389947327/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (117484201087/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-117484201087/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (166436163009/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-166436163009/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (288423/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-288423/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (127407/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-127407/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (200094569721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-200094569721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (288423/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-288423/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (97207168727/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-97207168727/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,8) true (101783858109/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-101783858109/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (83691988341/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-83691988341/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (36477555921/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-36477555921/200000000000))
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
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(1,[124, 279]), (-1,[247, 129]), (-1,[249, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (-1,[357, 139]), (1,[359, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 2 3 5 7 9
def clause : Clause := [[(-1,[357, 29]), (-1,[579, 23]), (-1,[379, 25]), (1,[359, 27])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (-1,[35, 269]), (1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [[(-1,[239, 159]), (1,[259, 139]), (-1,[129, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 6 4 5 7 8
def clause : Clause := [[(1,[457, 68]), (-1,[578, 46]), (-1,[478, 56]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (5,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,2,5,6,7⟩
def clause : Clause := [[(-1,[25, 67]), (1,[26, 57]), (-1,[27, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 7 4 5 6 8
def clause : Clause := [[(-1,[456, 378]), (1,[568, 347]), (-1,[468, 357]), (-1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 7 3 5 6 9
def clause : Clause := [[(1,[356, 479]), (-1,[569, 347]), (-1,[369, 457]), (-1,[359, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(-1,[56, 679]), (-1,[67, 569]), (1,[69, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,3,5,9⟩
def clause : Clause := [[(-1,[236, 569]), (1,[256, 369]), (-1,[269, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 8 2 3 5 6
def clause : Clause := [[(-1,[235, 678]), (1,[356, 278]), (-1,[256, 378]), (-1,[236, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C77.terms (by simpa [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    signed_clause hs C90.terms (by
      have h := p.upper_area.2
      norm_num [C90.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 73, 69], ⟨356, false, (686593/1000000)⟩⟩, ⟨.polynomial 1, [72, 70, 33], ⟨45, true, (9659/31250)⟩⟩, ⟨.polynomial 1, [18, 73, 71], ⟨456, false, (428443/1000000)⟩⟩, ⟨.polynomial 2, [16, 72, 66], ⟨568, false, (689209/1000000)⟩⟩, ⟨.polynomial 3, [79, 73, 78, 75, 20], ⟨36, true, (84189/500000)⟩⟩, ⟨.polynomial 4, [76, 72, 75, 74, 21], ⟨68, true, (147269/1000000)⟩⟩, ⟨.polynomial 5, [59, 55, 58, 56, 15], ⟨279, true, (16099/100000)⟩⟩, ⟨.polynomial 6, [48, 41, 47, 44, 8], ⟨137, true, (53349/500000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (53349/500000)⟩, ⟨279, true, (16099/100000)⟩, ⟨68, true, (147269/1000000)⟩, ⟨36, true, (84189/500000)⟩, ⟨568, false, (689209/1000000)⟩, ⟨456, false, (428443/1000000)⟩, ⟨45, true, (9659/31250)⟩, ⟨356, false, (686593/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 46, 59, 53, 18], ⟨146, true, (84229/500000)⟩⟩, ⟨.polynomial 8, [67, 35, 58, 50, 15], ⟨139, true, (235651/1000000)⟩⟩, ⟨.polynomial 9, [64, 36, 59, 43, 16], ⟨149, true, (7307/62500)⟩⟩, ⟨.polynomial 10, [79, 45, 72, 51, 29], ⟨579, true, (183/1600)⟩⟩, ⟨.polynomial 11, [84, 42, 79, 55, 26], ⟨358, true, (6337/62500)⟩⟩, ⟨.polynomial 12, [75, 6, 74, 61, 35], ⟨679, true, (4673/50000)⟩⟩, ⟨.polynomial 13, [54, 90, 2, 94, 48, 92, 15], ⟨27, true, (9769/100000)⟩⟩, ⟨.polynomial 14, [73, 86, 53, 94, 66, 90, 30], ⟨236, true, (56051/500000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (56051/500000)⟩, ⟨27, true, (9769/100000)⟩, ⟨679, true, (4673/50000)⟩, ⟨358, true, (6337/62500)⟩, ⟨579, true, (183/1600)⟩, ⟨149, true, (7307/62500)⟩, ⟨139, true, (235651/1000000)⟩, ⟨146, true, (84229/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [56, 68, 50, 71, 55, 69, 28], ⟨579, true, (3189/25000)⟩⟩, ⟨.polynomial 16, [58, 65, 43, 1, 56, 68, 17], ⟨256, true, (141957/1000000)⟩⟩, ⟨.polynomial 17, [16, 65, 48, 3, 85, 71, 32], ⟨257, true, (140251/1000000)⟩⟩, ⟨.polynomial 18, [83, 6, 43, 93, 13, 59, 18], ⟨78, true, (31921/250000)⟩⟩, ⟨.polynomial 19, [74, 60, 70, 66, 73, 61, 31], ⟨147, true, (48251/250000)⟩⟩, ⟨.polynomial 20, [74, 60, 14, 67, 73, 61, 32], ⟨479, true, (112289/1000000)⟩⟩, ⟨.polynomial 21, [20, 60, 91, 67, 93, 63, 41], ⟨456, true, (215131/1000000)⟩⟩, ⟨.polynomial 22, [92, 15, 87, 64, 91, 61, 42], ⟨567, true, (142089/1000000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (142089/1000000)⟩, ⟨456, true, (215131/1000000)⟩, ⟨479, true, (112289/1000000)⟩, ⟨147, true, (48251/250000)⟩, ⟨78, true, (31921/250000)⟩, ⟨257, true, (140251/1000000)⟩, ⟨256, true, (141957/1000000)⟩, ⟨579, true, (3189/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [78, 58, 13, 81, 73, 68, 31], ⟨137, true, (13927/125000)⟩⟩, ⟨.polynomial 24, [105, 56, 99, 78, 103, 69, 36], ⟨47, true, (66519/500000)⟩⟩, ⟨.polynomial 25, [100, 50, 66, 20, 94, 62, 22], ⟨37, true, (75583/500000)⟩⟩, ⟨.polynomial 26, [107, 52, 86, 89, 101, 75, 50], ⟨369, true, (161161/1000000)⟩⟩, ⟨.polynomial 27, [105, 97, 10], ⟨25, true, (327957/1000000)⟩⟩, ⟨.polynomial 28, [24, 91, 1], ⟨39, true, (422539/1000000)⟩⟩, ⟨.polynomial 29, [101, 99, 7], ⟨45, true, (401131/1000000)⟩⟩, ⟨.polynomial 30, [102, 97, 22], ⟨14, true, (177229/500000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (177229/500000)⟩, ⟨45, true, (401131/1000000)⟩, ⟨39, true, (422539/1000000)⟩, ⟨25, true, (327957/1000000)⟩, ⟨369, true, (161161/1000000)⟩, ⟨37, true, (75583/500000)⟩, ⟨47, true, (66519/500000)⟩, ⟨137, true, (13927/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨14, true, (177229/500000)⟩, ⟨45, true, (401131/1000000)⟩, ⟨39, true, (422539/1000000)⟩, ⟨25, true, (327957/1000000)⟩, ⟨37, true, (75583/500000)⟩, ⟨47, true, (66519/500000)⟩, ⟨137, true, (13927/125000)⟩, ⟨567, true, (142089/1000000)⟩, ⟨456, true, (215131/1000000)⟩, ⟨479, true, (112289/1000000)⟩, ⟨147, true, (48251/250000)⟩, ⟨78, true, (31921/250000)⟩, ⟨257, true, (140251/1000000)⟩, ⟨256, true, (141957/1000000)⟩, ⟨579, true, (3189/25000)⟩, ⟨236, true, (56051/500000)⟩, ⟨679, true, (4673/50000)⟩, ⟨358, true, (6337/62500)⟩, ⟨149, true, (7307/62500)⟩, ⟨139, true, (235651/1000000)⟩, ⟨36, true, (84189/500000)⟩, ⟨456, false, (428443/1000000)⟩, ⟨139, false, (160264349707/250000000000)⟩, ⟨359, false, (640091/1000000)⟩, ⟨135, false, (872593/1000000)⟩, ⟨349, false, (706892910461/1000000000000)⟩, ⟨134, false, (854709/1000000)⟩, ⟨129, false, (115630213677/250000000000)⟩, ⟨125, false, (402792831273/500000000000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨124, false, (854709/1000000)⟩, ⟨123, false, (318456881019/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨48, false, (364959/500000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨39, false, (411252069419/500000000000)⟩, ⟨13, false, (318460668687/500000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨25, false, (153787013121/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (145291/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (117484201087/200000000000)⟩, ⟨349, true, (166436163009/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (288423/500000)⟩, ⟨345, true, (127407/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (200094569721/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (288423/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (101783858109/1000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 27, 29, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 65, 66, 67, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 88, 89, 92, 94, 96, 97, 98, 99, 101, 103, 104, 106, 108, 109, 112] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [5, 11, 45], ⟨48, true, (176861/500000)⟩⟩, ⟨.polynomial 32, [75, 71, 8], ⟨57, true, (328089/1000000)⟩⟩, ⟨.polynomial 33, [72, 71, 18], ⟨79, true, (13973/50000)⟩⟩, ⟨.polynomial 34, [70, 15, 56], ⟨235, true, (326251/1000000)⟩⟩, ⟨.polynomial 35, [19, 66, 56], ⟨123, true, (149051/500000)⟩⟩, ⟨.polynomial 36, [58, 55, 19], ⟨359, true, (7839/25000)⟩⟩, ⟨.polynomial 37, [6, 42], ⟨15, true, (3539/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [49, 20, 81, 86, 78, 68, 51], ⟨169, true, (757/6250)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (757/6250)⟩, ⟨15, true, (3539/25000)⟩, ⟨359, true, (7839/25000)⟩, ⟨123, true, (149051/500000)⟩, ⟨235, true, (326251/1000000)⟩, ⟨79, true, (13973/50000)⟩, ⟨57, true, (328089/1000000)⟩, ⟨48, true, (176861/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [49, 68, 77, 87, 85, 4, 2], ⟨356, true, (198533/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [48, 62, 7, 13, 82, 26], ⟨578, true, (14011/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 63, 8, 14, 81, 29, 54], ⟨179, true, (29327/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 63, 83, 31, 8, 61, 0], ⟨679, true, (26881/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [48, 20, 86, 87, 11, 85], ⟨68, true, (158579/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [49, 21, 87, 88, 93, 81, 9], ⟨236, true, (19557/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [50, 22, 88, 89, 53, 73], ⟨356, false, (147291/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [51, 23, 89, 90, 49, 63], ⟨568, false, (149049/250000)⟩⟩]
def state5 : List Endpoint := [⟨568, false, (149049/250000)⟩, ⟨356, false, (147291/250000)⟩, ⟨236, true, (19557/125000)⟩, ⟨68, true, (158579/1000000)⟩, ⟨679, true, (26881/200000)⟩, ⟨179, true, (29327/200000)⟩, ⟨578, true, (14011/125000)⟩, ⟨356, true, (198533/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [50, 6, 27, 14, 96, 12, 82], ⟨237, true, (31757/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [50, 74, 81, 0, 20, 94, 18], ⟨57, true, (395999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [51, 75, 82, 1, 97, 38, 93], ⟨67, true, (52003/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [52, 76, 83, 2, 32, 10, 27], ⟨567, true, (193801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 72, 82, 6, 83, 75, 38], ⟨469, true, (11863/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [48, 13, 81, 83, 4, 27, 71], ⟨367, true, (105613/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [49, 14, 82, 84, 86, 32, 31], ⟨467, true, (58493/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 33, 29, 80, 17, 70, 67], ⟨579, true, (28561/200000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (28561/200000)⟩, ⟨467, true, (58493/500000)⟩, ⟨367, true, (105613/1000000)⟩, ⟨469, true, (11863/62500)⟩, ⟨567, true, (193801/1000000)⟩, ⟨67, true, (52003/500000)⟩, ⟨57, true, (395999/1000000)⟩, ⟨237, true, (31757/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [49, 33, 74, 81, 19, 89, 85], ⟨127, true, (321219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [10, 5, 3, 78, 81, 73, 71], ⟨478, true, (3059/25000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [49, 2, 76, 79, 106, 29, 104], ⟨27, true, (154161/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 70, 17, 7, 104, 47, 103], ⟨37, true, (206683/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [12, 71, 18, 8, 101, 15], ⟨78, true, (13807/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [13, 72, 19, 9, 25, 15, 95], ⟨237, true, (70657/500000)⟩⟩, ⟨.polynomial 38, [11, 8], ⟨35, true, (716469/1000000)⟩⟩, ⟨.polynomial 39, [12, 74], ⟨58, true, (43991/62500)⟩⟩]
def state7 : List Endpoint := [⟨58, true, (43991/62500)⟩, ⟨35, true, (716469/1000000)⟩, ⟨237, true, (70657/500000)⟩, ⟨78, true, (13807/100000)⟩, ⟨37, true, (206683/1000000)⟩, ⟨27, true, (154161/1000000)⟩, ⟨478, true, (3059/25000)⟩, ⟨127, true, (321219/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨58, true, (43991/62500)⟩, ⟨35, true, (716469/1000000)⟩, ⟨237, true, (70657/500000)⟩, ⟨78, true, (13807/100000)⟩, ⟨37, true, (206683/1000000)⟩, ⟨27, true, (154161/1000000)⟩, ⟨478, true, (3059/25000)⟩, ⟨127, true, (321219/1000000)⟩, ⟨579, true, (28561/200000)⟩, ⟨467, true, (58493/500000)⟩, ⟨469, true, (11863/62500)⟩, ⟨67, true, (52003/500000)⟩, ⟨57, true, (395999/1000000)⟩, ⟨568, false, (149049/250000)⟩, ⟨356, false, (147291/250000)⟩, ⟨236, true, (19557/125000)⟩, ⟨679, true, (26881/200000)⟩, ⟨356, true, (198533/500000)⟩, ⟨169, true, (757/6250)⟩, ⟨15, true, (3539/25000)⟩, ⟨45, true, (401131/1000000)⟩, ⟨39, true, (422539/1000000)⟩, ⟨25, true, (327957/1000000)⟩, ⟨47, true, (66519/500000)⟩, ⟨358, true, (6337/62500)⟩, ⟨456, false, (428443/1000000)⟩, ⟨139, false, (160264349707/250000000000)⟩, ⟨359, false, (640091/1000000)⟩, ⟨135, false, (872593/1000000)⟩, ⟨349, false, (706892910461/1000000000000)⟩, ⟨129, false, (115630213677/250000000000)⟩, ⟨125, false, (402792831273/500000000000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨124, false, (854709/1000000)⟩, ⟨123, false, (318456881019/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨48, false, (364959/500000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨39, false, (411252069419/500000000000)⟩, ⟨13, false, (318460668687/500000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨25, false, (153787013121/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (145291/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (117484201087/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (288423/500000)⟩, ⟨345, true, (127407/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (200094569721/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (288423/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 20, 23, 24, 25, 33, 34, 35, 37, 49, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 101, 103, 104, 106, 107, 110, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [4, 23, 56], ⟨34, true, (432721/1000000)⟩⟩, ⟨.polynomial 41, [43, 13, 54], ⟨37, false, (191797/500000)⟩⟩, ⟨.polynomial 41, [44, 6, 55], ⟨57, false, (57291/100000)⟩⟩, ⟨.polynomial 42, [26, 6, 9], ⟨48, true, (98367/250000)⟩⟩, ⟨.polynomial 43, [73, 69, 14], ⟨49, true, (5872/15625)⟩⟩, ⟨.polynomial 44, [16, 70, 21], ⟨79, true, (331411/1000000)⟩⟩, ⟨.polynomial 45, [8, 68, 62], ⟨234, true, (163657/500000)⟩⟩, ⟨.polynomial 46, [22, 67, 59], ⟨123, true, (42807/125000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (42807/125000)⟩, ⟨234, true, (163657/500000)⟩, ⟨79, true, (331411/1000000)⟩, ⟨49, true, (5872/15625)⟩, ⟨48, true, (98367/250000)⟩, ⟨57, false, (57291/100000)⟩, ⟨37, false, (191797/500000)⟩, ⟨34, true, (432721/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [68, 67, 26], ⟨129, true, (3839/12500)⟩⟩, ⟨.polynomial 48, [62, 59, 17], ⟨359, true, (65761/200000)⟩⟩, ⟨.polynomial 49, [19, 16, 56], ⟨468, true, (166173/500000)⟩⟩, ⟨.polynomial 50, [83, 31, 33, 10, 53], ⟨24, true, (102693/500000)⟩⟩, ⟨.polynomial 3, [11, 80, 13, 81, 51], ⟨36, true, (173937/1000000)⟩⟩, ⟨.polynomial 4, [82, 13, 9, 81, 52], ⟨68, true, (166087/1000000)⟩⟩, ⟨.polynomial 51, [7, 5, 6, 75, 47], ⟨239, true, (69489/250000)⟩⟩, ⟨.polynomial 52, [87, 39, 16, 79, 50], ⟨38, true, (10207/100000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (10207/100000)⟩, ⟨239, true, (69489/250000)⟩, ⟨68, true, (166087/1000000)⟩, ⟨36, true, (173937/1000000)⟩, ⟨24, true, (102693/500000)⟩, ⟨468, true, (166173/500000)⟩, ⟨359, true, (65761/200000)⟩, ⟨129, true, (3839/12500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [0, 66, 37, 67, 14], ⟨389, true, (31797/250000)⟩⟩, ⟨.polynomial 54, [9, 72, 81, 74, 53], ⟨138, true, (134233/1000000)⟩⟩, ⟨.polynomial 55, [38, 71, 30, 76, 60], ⟨457, true, (100571/1000000)⟩⟩, ⟨.polynomial 56, [20, 66, 38, 9, 47], ⟨59, true, (64851/500000)⟩⟩, ⟨.polynomial 8, [12, 67, 11, 74, 51], ⟨139, true, (263481/1000000)⟩⟩, ⟨.polynomial 9, [84, 68, 12, 70, 52], ⟨149, true, (121983/1000000)⟩⟩, ⟨.polynomial 57, [34, 73, 25, 75, 20], ⟨578, true, (129481/1000000)⟩⟩, ⟨.polynomial 10, [35, 73, 17, 76, 21], ⟨579, true, (44089/250000)⟩⟩]
def state10 : List Endpoint := [⟨579, true, (44089/250000)⟩, ⟨578, true, (129481/1000000)⟩, ⟨149, true, (121983/1000000)⟩, ⟨139, true, (263481/1000000)⟩, ⟨59, true, (64851/500000)⟩, ⟨457, true, (100571/1000000)⟩, ⟨138, true, (134233/1000000)⟩, ⟨389, true, (31797/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [8, 72, 24, 79, 62], ⟨358, true, (25671/250000)⟩⟩, ⟨.polynomial 58, [10, 72, 16, 15, 51], ⟨259, true, (24731/125000)⟩⟩, ⟨.polynomial 16, [80, 85, 73, 41, 16, 86, 52], ⟨256, true, (4863/31250)⟩⟩, ⟨.polynomial 59, [85, 32, 47, 29, 28, 89, 70], ⟨257, true, (17823/100000)⟩⟩, ⟨.polynomial 60, [16, 81, 90, 29, 33, 86, 63], ⟨47, true, (70703/500000)⟩⟩, ⟨.polynomial 61, [0, 19, 23, 87, 24, 82, 71], ⟨479, true, (70863/500000)⟩⟩, ⟨.polynomial 18, [41, 5, 76, 31, 16, 83, 44], ⟨78, true, (157439/1000000)⟩⟩, ⟨.polynomial 19, [94, 84, 38, 89, 93, 85, 66], ⟨147, true, (100111/500000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (100111/500000)⟩, ⟨78, true, (157439/1000000)⟩, ⟨479, true, (70863/500000)⟩, ⟨47, true, (70703/500000)⟩, ⟨257, true, (17823/100000)⟩, ⟨256, true, (4863/31250)⟩, ⟨259, true, (24731/125000)⟩, ⟨358, true, (25671/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [52, 84, 100, 89, 101, 86, 73], ⟨456, true, (228571/1000000)⟩⟩, ⟨.polynomial 62, [80, 48, 24, 50, 7, 85, 64], ⟨369, true, (96139/500000)⟩⟩, ⟨.polynomial 63, [54, 85, 82, 38, 30, 87, 71], ⟨347, true, (26599/250000)⟩⟩, ⟨.polynomial 24, [107, 16, 36, 97, 57, 0, 70], ⟨47, true, (148793/1000000)⟩⟩, ⟨.polynomial 27, [107, 104, 9], ⟨25, true, (21351/62500)⟩⟩, ⟨.polynomial 64, [41, 1, 2], ⟨34, true, (28867/62500)⟩⟩, ⟨.polynomial 29, [107, 106, 5], ⟨45, true, (414571/1000000)⟩⟩, ⟨.polynomial 65, [41, 101, 4], ⟨234, true, (34071/100000)⟩⟩]
def state12 : List Endpoint := [⟨234, true, (34071/100000)⟩, ⟨45, true, (414571/1000000)⟩, ⟨34, true, (28867/62500)⟩, ⟨25, true, (21351/62500)⟩, ⟨47, true, (148793/1000000)⟩, ⟨347, true, (26599/250000)⟩, ⟨369, true, (96139/500000)⟩, ⟨456, true, (228571/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [42, 12, 93], ⟨235, true, (6446/15625)⟩⟩, ⟨.polynomial 66, [6, 91, 11], ⟨349, true, (170561/500000)⟩⟩, ⟨.polynomial 36, [95, 92, 18], ⟨359, true, (90589/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [88, 16, 111, 114, 109, 34, 90], ⟨169, true, (125371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [88, 103, 109, 115, 45, 3, 1], ⟨356, true, (89647/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [89, 104, 110, 116, 49, 47, 95], ⟨367, true, (12741/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [90, 105, 111, 117, 58, 18, 22], ⟨567, true, (223409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [89, 2, 115, 34, 89], ⟨36, false, (165679/500000)⟩⟩]
def state13 : List Endpoint := [⟨36, false, (165679/500000)⟩, ⟨567, true, (223409/1000000)⟩, ⟨367, true, (12741/100000)⟩, ⟨356, true, (89647/200000)⟩, ⟨169, true, (125371/1000000)⟩, ⟨359, true, (90589/250000)⟩, ⟨349, true, (170561/500000)⟩, ⟨235, true, (6446/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨36, false, (165679/500000)⟩, ⟨567, true, (223409/1000000)⟩, ⟨367, true, (12741/100000)⟩, ⟨356, true, (89647/200000)⟩, ⟨169, true, (125371/1000000)⟩, ⟨359, true, (90589/250000)⟩, ⟨349, true, (170561/500000)⟩, ⟨235, true, (6446/15625)⟩, ⟨234, true, (34071/100000)⟩, ⟨45, true, (414571/1000000)⟩, ⟨34, true, (28867/62500)⟩, ⟨25, true, (21351/62500)⟩, ⟨47, true, (148793/1000000)⟩, ⟨347, true, (26599/250000)⟩, ⟨369, true, (96139/500000)⟩, ⟨456, true, (228571/1000000)⟩, ⟨147, true, (100111/500000)⟩, ⟨78, true, (157439/1000000)⟩, ⟨479, true, (70863/500000)⟩, ⟨257, true, (17823/100000)⟩, ⟨358, true, (25671/250000)⟩, ⟨578, true, (129481/1000000)⟩, ⟨149, true, (121983/1000000)⟩, ⟨139, true, (263481/1000000)⟩, ⟨59, true, (64851/500000)⟩, ⟨138, true, (134233/1000000)⟩, ⟨389, true, (31797/250000)⟩, ⟨38, true, (10207/100000)⟩, ⟨36, true, (173937/1000000)⟩, ⟨468, true, (166173/500000)⟩, ⟨129, true, (3839/12500)⟩, ⟨123, true, (42807/125000)⟩, ⟨79, true, (331411/1000000)⟩, ⟨57, false, (57291/100000)⟩, ⟨35, true, (716469/1000000)⟩, ⟨37, true, (206683/1000000)⟩, ⟨67, true, (52003/500000)⟩, ⟨57, true, (395999/1000000)⟩, ⟨568, false, (149049/250000)⟩, ⟨356, false, (147291/250000)⟩, ⟨15, true, (3539/25000)⟩, ⟨456, false, (428443/1000000)⟩, ⟨139, false, (160264349707/250000000000)⟩, ⟨359, false, (640091/1000000)⟩, ⟨135, false, (872593/1000000)⟩, ⟨349, false, (706892910461/1000000000000)⟩, ⟨129, false, (115630213677/250000000000)⟩, ⟨125, false, (402792831273/500000000000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨124, false, (854709/1000000)⟩, ⟨123, false, (318456881019/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨48, false, (364959/500000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨39, false, (411252069419/500000000000)⟩, ⟨13, false, (318460668687/500000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨25, false, (153787013121/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (117484201087/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (288423/500000)⟩, ⟨345, true, (127407/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (200094569721/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (288423/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 25, 26, 27, 28, 30, 31, 32, 35, 37, 39, 40, 42, 45, 49, 52, 59, 60, 61, 62, 67, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [58, 3, 82, 28, 27, 53], ⟨68, false, (321473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [59, 69, 38, 36, 25, 6], ⟨579, true, (178267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 70, 39, 37, 82, 25, 65], ⟨179, true, (170367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [60, 70, 84, 31, 35, 68, 0], ⟨679, true, (148939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [59, 19, 86, 87, 14, 38], ⟨36, true, (178349/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [60, 20, 87, 88, 91, 13, 12], ⟨236, true, (178857/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [39, 7, 42, 88, 67, 25], ⟨256, false, (187343/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [40, 8, 43, 89, 63, 12, 72], ⟨369, false, (57349/125000)⟩⟩]
def state14 : List Endpoint := [⟨369, false, (57349/125000)⟩, ⟨256, false, (187343/500000)⟩, ⟨236, true, (178857/1000000)⟩, ⟨36, true, (178349/1000000)⟩, ⟨679, true, (148939/1000000)⟩, ⟨179, true, (170367/1000000)⟩, ⟨579, true, (178267/1000000)⟩, ⟨68, false, (321473/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 29, 25, 45, 94, 15, 86], ⟨237, true, (150481/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [61, 22, 85, 0, 20, 43, 18], ⟨57, true, (413587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [62, 23, 86, 1, 95, 5, 93], ⟨67, true, (52731/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [61, 78, 85, 5, 86, 17, 33], ⟨469, true, (194603/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [58, 16, 85, 86, 20, 83, 18], ⟨346, true, (388273/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [59, 17, 86, 87, 91, 38, 39], ⟨368, true, (21633/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [60, 18, 87, 88, 90, 30, 32], ⟨467, true, (31089/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [60, 33, 80, 28, 46, 92, 45], ⟨127, true, (34969/100000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (34969/100000)⟩, ⟨467, true, (31089/250000)⟩, ⟨368, true, (21633/200000)⟩, ⟨346, true, (388273/1000000)⟩, ⟨469, true, (194603/1000000)⟩, ⟨67, true, (52731/500000)⟩, ⟨57, true, (413587/1000000)⟩, ⟨237, true, (150481/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [55, 17, 18, 84, 86, 80, 45], ⟨478, true, (6539/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [60, 15, 82, 85, 103, 28, 101], ⟨27, true, (78073/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [56, 80, 39, 19, 52, 13, 45], ⟨37, true, (8579/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [57, 81, 40, 20, 26, 13, 97], ⟨237, true, (161491/1000000)⟩⟩, ⟨.polynomial 38, [9, 22], ⟨35, true, (369861/500000)⟩⟩, ⟨.polynomial 40, [2, 33, 34], ⟨34, true, (14677/31250)⟩⟩, ⟨.polynomial 41, [80, 12, 90], ⟨37, false, (183003/500000)⟩⟩, ⟨.polynomial 67, [18, 102, 37], ⟨39, true, (463627/1000000)⟩⟩]
def state16 : List Endpoint := [⟨39, true, (463627/1000000)⟩, ⟨37, false, (183003/500000)⟩, ⟨34, true, (14677/31250)⟩, ⟨35, true, (369861/500000)⟩, ⟨237, true, (161491/1000000)⟩, ⟨37, true, (8579/40000)⟩, ⟨27, true, (78073/500000)⟩, ⟨478, true, (6539/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨39, true, (463627/1000000)⟩, ⟨37, false, (183003/500000)⟩, ⟨34, true, (14677/31250)⟩, ⟨35, true, (369861/500000)⟩, ⟨237, true, (161491/1000000)⟩, ⟨37, true, (8579/40000)⟩, ⟨27, true, (78073/500000)⟩, ⟨478, true, (6539/50000)⟩, ⟨127, true, (34969/100000)⟩, ⟨467, true, (31089/250000)⟩, ⟨368, true, (21633/200000)⟩, ⟨346, true, (388273/1000000)⟩, ⟨469, true, (194603/1000000)⟩, ⟨67, true, (52731/500000)⟩, ⟨369, false, (57349/125000)⟩, ⟨256, false, (187343/500000)⟩, ⟨236, true, (178857/1000000)⟩, ⟨679, true, (148939/1000000)⟩, ⟨579, true, (178267/1000000)⟩, ⟨68, false, (321473/1000000)⟩, ⟨36, false, (165679/500000)⟩, ⟨567, true, (223409/1000000)⟩, ⟨356, true, (89647/200000)⟩, ⟨169, true, (125371/1000000)⟩, ⟨45, true, (414571/1000000)⟩, ⟨25, true, (21351/62500)⟩, ⟨47, true, (148793/1000000)⟩, ⟨347, true, (26599/250000)⟩, ⟨78, true, (157439/1000000)⟩, ⟨358, true, (25671/250000)⟩, ⟨578, true, (129481/1000000)⟩, ⟨568, false, (149049/250000)⟩, ⟨356, false, (147291/250000)⟩, ⟨15, true, (3539/25000)⟩, ⟨456, false, (428443/1000000)⟩, ⟨139, false, (160264349707/250000000000)⟩, ⟨359, false, (640091/1000000)⟩, ⟨135, false, (872593/1000000)⟩, ⟨349, false, (706892910461/1000000000000)⟩, ⟨129, false, (115630213677/250000000000)⟩, ⟨125, false, (402792831273/500000000000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨124, false, (854709/1000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨48, false, (364959/500000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨39, false, (411252069419/500000000000)⟩, ⟨13, false, (318460668687/500000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨25, false, (153787013121/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (117484201087/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (288423/500000)⟩, ⟨345, true, (127407/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (200094569721/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (288423/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 22, 23, 24, 25, 27, 28, 33, 35, 36, 37, 41, 44, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [26, 28, 7], ⟨48, true, (109253/250000)⟩⟩, ⟨.polynomial 43, [76, 72, 13], ⟨49, true, (380603/1000000)⟩⟩, ⟨.polynomial 68, [76, 15, 23], ⟨57, true, (421871/1000000)⟩⟩, ⟨.polynomial 69, [0, 31, 33], ⟨58, true, (708791/1000000)⟩⟩, ⟨.polynomial 44, [17, 75, 21], ⟨79, true, (347401/1000000)⟩⟩, ⟨.polynomial 45, [9, 73, 32], ⟨234, true, (360887/1000000)⟩⟩, ⟨.polynomial 46, [22, 72, 65], ⟨123, true, (364857/1000000)⟩⟩, ⟨.polynomial 47, [73, 72, 30], ⟨129, true, (311371/1000000)⟩⟩]
def state17 : List Endpoint := [⟨129, true, (311371/1000000)⟩, ⟨123, true, (364857/1000000)⟩, ⟨234, true, (360887/1000000)⟩, ⟨79, true, (347401/1000000)⟩, ⟨58, true, (708791/1000000)⟩, ⟨57, true, (421871/1000000)⟩, ⟨49, true, (380603/1000000)⟩, ⟨48, true, (109253/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [68, 65, 26], ⟨359, true, (364267/1000000)⟩⟩, ⟨.polynomial 49, [18, 16, 63], ⟨468, true, (43517/125000)⟩⟩, ⟨.polynomial 3, [12, 84, 13, 85, 57], ⟨36, true, (22881/125000)⟩⟩, ⟨.polynomial 4, [86, 7, 10, 85, 58], ⟨68, true, (10839/62500)⟩⟩, ⟨.polynomial 51, [6, 4, 5, 79, 54], ⟨239, true, (302303/1000000)⟩⟩, ⟨.polynomial 52, [91, 42, 16, 83, 56], ⟨38, true, (105133/1000000)⟩⟩, ⟨.polynomial 53, [0, 71, 14, 72, 15], ⟨389, true, (72259/500000)⟩⟩, ⟨.polynomial 54, [8, 77, 85, 78, 59], ⟨138, true, (4297/31250)⟩⟩]
def state18 : List Endpoint := [⟨138, true, (4297/31250)⟩, ⟨389, true, (72259/500000)⟩, ⟨38, true, (105133/1000000)⟩, ⟨239, true, (302303/1000000)⟩, ⟨68, true, (10839/62500)⟩, ⟨36, true, (22881/125000)⟩, ⟨468, true, (43517/125000)⟩, ⟨359, true, (364267/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [19, 71, 49, 7, 53], ⟨59, true, (137933/1000000)⟩⟩, ⟨.polynomial 70, [92, 39, 91, 28, 37], ⟨456, true, (234777/1000000)⟩⟩, ⟨.polynomial 57, [15, 76, 46, 78, 19], ⟨578, true, (147199/1000000)⟩⟩, ⟨.polynomial 10, [16, 76, 14, 79, 20], ⟨579, true, (195467/1000000)⟩⟩, ⟨.polynomial 11, [6, 76, 16, 82, 66], ⟨358, true, (103703/1000000)⟩⟩, ⟨.polynomial 58, [8, 76, 13, 12, 56], ⟨259, true, (44157/200000)⟩⟩, ⟨.polynomial 71, [3, 97, 29, 96, 78, 35, 41], ⟨457, true, (55463/500000)⟩⟩, ⟨.polynomial 16, [84, 88, 78, 39, 14, 89, 38], ⟨139, true, (28061/100000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (28061/100000)⟩, ⟨457, true, (55463/500000)⟩, ⟨259, true, (44157/200000)⟩, ⟨358, true, (103703/1000000)⟩, ⟨579, true, (195467/1000000)⟩, ⟨578, true, (147199/1000000)⟩, ⟨456, true, (234777/1000000)⟩, ⟨59, true, (137933/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [85, 89, 79, 40, 15, 90, 59], ⟨256, true, (164011/1000000)⟩⟩, ⟨.polynomial 59, [89, 31, 49, 29, 28, 93, 76], ⟨257, true, (194037/1000000)⟩⟩, ⟨.polynomial 61, [52, 17, 21, 90, 24, 86, 76], ⟨479, true, (76701/500000)⟩⟩, ⟨.polynomial 18, [40, 6, 81, 30, 15, 87, 59], ⟨78, true, (162703/1000000)⟩⟩, ⟨.polynomial 19, [97, 88, 36, 92, 96, 89, 71], ⟨147, true, (20509/100000)⟩⟩, ⟨.polynomial 72, [84, 18, 101, 51, 12, 88, 43], ⟨15, true, (38981/250000)⟩⟩, ⟨.polynomial 62, [85, 46, 22, 52, 8, 89, 70], ⟨369, true, (43877/200000)⟩⟩, ⟨.polynomial 63, [55, 89, 87, 36, 30, 91, 76], ⟨347, true, (113279/1000000)⟩⟩]
def state20 : List Endpoint := [⟨347, true, (113279/1000000)⟩, ⟨369, true, (43877/200000)⟩, ⟨15, true, (38981/250000)⟩, ⟨147, true, (20509/100000)⟩, ⟨78, true, (162703/1000000)⟩, ⟨479, true, (76701/500000)⟩, ⟨257, true, (194037/1000000)⟩, ⟨256, true, (164011/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨347, true, (113279/1000000)⟩, ⟨369, true, (43877/200000)⟩, ⟨15, true, (38981/250000)⟩, ⟨147, true, (20509/100000)⟩, ⟨78, true, (162703/1000000)⟩, ⟨479, true, (76701/500000)⟩, ⟨257, true, (194037/1000000)⟩, ⟨256, true, (164011/1000000)⟩, ⟨139, true, (28061/100000)⟩, ⟨457, true, (55463/500000)⟩, ⟨358, true, (103703/1000000)⟩, ⟨579, true, (195467/1000000)⟩, ⟨578, true, (147199/1000000)⟩, ⟨456, true, (234777/1000000)⟩, ⟨59, true, (137933/1000000)⟩, ⟨138, true, (4297/31250)⟩, ⟨389, true, (72259/500000)⟩, ⟨38, true, (105133/1000000)⟩, ⟨68, true, (10839/62500)⟩, ⟨36, true, (22881/125000)⟩, ⟨468, true, (43517/125000)⟩, ⟨359, true, (364267/1000000)⟩, ⟨129, true, (311371/1000000)⟩, ⟨79, true, (347401/1000000)⟩, ⟨57, true, (421871/1000000)⟩, ⟨35, true, (369861/500000)⟩, ⟨237, true, (161491/1000000)⟩, ⟨368, true, (21633/200000)⟩, ⟨67, true, (52731/500000)⟩, ⟨169, true, (125371/1000000)⟩, ⟨25, true, (21351/62500)⟩, ⟨568, false, (149049/250000)⟩, ⟨356, false, (147291/250000)⟩, ⟨456, false, (428443/1000000)⟩, ⟨139, false, (160264349707/250000000000)⟩, ⟨359, false, (640091/1000000)⟩, ⟨135, false, (872593/1000000)⟩, ⟨349, false, (706892910461/1000000000000)⟩, ⟨129, false, (115630213677/250000000000)⟩, ⟨125, false, (402792831273/500000000000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨48, false, (364959/500000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨39, false, (411252069419/500000000000)⟩, ⟨13, false, (318460668687/500000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨25, false, (153787013121/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (117484201087/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (288423/500000)⟩, ⟨345, true, (127407/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (288423/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 29, 35, 36, 42, 45, 55, 57, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [75, 9, 25, 65, 30, 0, 41], ⟨47, true, (158093/1000000)⟩⟩, ⟨.polynomial 73, [26, 30, 22, 71, 15, 58, 47], ⟨156, true, (2649/15625)⟩⟩, ⟨.polynomial 25, [27, 54, 60, 20, 26, 29, 33], ⟨37, true, (109489/500000)⟩⟩, ⟨.polynomial 27, [77, 74, 10], ⟨25, true, (350011/1000000)⟩⟩, ⟨.polynomial 64, [1, 3, 4], ⟨34, true, (9807/20000)⟩⟩, ⟨.polynomial 74, [53, 2, 63], ⟨57, false, (112123/200000)⟩⟩, ⟨.polynomial 29, [78, 77, 19], ⟨45, true, (420777/1000000)⟩⟩, ⟨.polynomial 65, [33, 72, 7], ⟨234, true, (36777/100000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (36777/100000)⟩, ⟨45, true, (420777/1000000)⟩, ⟨57, false, (112123/200000)⟩, ⟨34, true, (9807/20000)⟩, ⟨25, true, (350011/1000000)⟩, ⟨37, true, (109489/500000)⟩, ⟨156, true, (2649/15625)⟩, ⟨47, true, (158093/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [34, 14, 66], ⟨235, true, (28033/62500)⟩⟩, ⟨.polynomial 75, [16, 73, 7], ⟨125, true, (426547/1000000)⟩⟩, ⟨.polynomial 66, [10, 65, 15], ⟨349, true, (359681/1000000)⟩⟩, ⟨.polynomial 36, [69, 66, 22], ⟨359, true, (381467/1000000)⟩⟩, ⟨.polynomial 76, [0, 44], ⟨569, true, (161773/1000000)⟩⟩, ⟨.polynomial 77, [5], ⟨123, true, (36777/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [65, 21, 85, 88, 83, 36, 67], ⟨169, true, (63007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [65, 78, 83, 89, 40, 6, 3], ⟨356, true, (47181/100000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (47181/100000)⟩, ⟨169, true, (63007/500000)⟩, ⟨123, true, (36777/100000)⟩, ⟨569, true, (161773/1000000)⟩, ⟨359, true, (381467/1000000)⟩, ⟨349, true, (359681/1000000)⟩, ⟨125, true, (426547/1000000)⟩, ⟨235, true, (28033/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [66, 79, 84, 90, 13, 42, 71], ⟨367, true, (33577/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [67, 80, 85, 91, 41, 23, 28], ⟨567, true, (15171/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [66, 2, 89, 37, 66], ⟨36, false, (307783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [67, 3, 90, 38, 36, 62], ⟨68, false, (297501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, false⟩, [68, 4, 91, 39, 13, 82], ⟨456, true, (60273/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [69, 79, 45, 18, 35, 9], ⟨579, true, (199127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 80, 46, 19, 91, 30, 75], ⟨179, true, (183703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 80, 93, 42, 46, 78, 0], ⟨679, true, (156213/1000000)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (156213/1000000)⟩, ⟨179, true, (183703/1000000)⟩, ⟨579, true, (199127/1000000)⟩, ⟨456, true, (60273/250000)⟩, ⟨68, false, (297501/1000000)⟩, ⟨36, false, (307783/1000000)⟩, ⟨567, true, (15171/62500)⟩, ⟨367, true, (33577/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [69, 3, 95, 96, 19, 49], ⟨36, true, (186179/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [70, 4, 96, 97, 100, 17, 16], ⟨236, true, (188399/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [20, 8, 54, 97, 77, 32], ⟨256, false, (365193/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [21, 9, 55, 98, 73, 15, 82], ⟨369, false, (444143/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [70, 28, 93, 54, 24, 53, 21], ⟨57, true, (212429/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [71, 29, 94, 55, 103, 4, 101], ⟨67, true, (21321/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [68, 15, 93, 94, 22, 91, 19], ⟨346, true, (8111/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [69, 16, 94, 95, 98, 46, 47], ⟨368, true, (112307/1000000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (112307/1000000)⟩, ⟨346, true, (8111/20000)⟩, ⟨67, true, (21321/200000)⟩, ⟨57, true, (212429/500000)⟩, ⟨369, false, (444143/1000000)⟩, ⟨256, false, (365193/1000000)⟩, ⟨236, true, (188399/1000000)⟩, ⟨36, true, (186179/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [70, 17, 95, 96, 97, 35, 37], ⟨467, true, (127683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [70, 38, 88, 33, 19, 99, 55], ⟨127, true, (44817/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [66, 16, 17, 92, 94, 88, 54], ⟨478, true, (133273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [70, 13, 90, 93, 110, 31, 108], ⟨27, true, (31473/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [67, 88, 48, 18, 61, 11, 53], ⟨37, true, (224131/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [68, 89, 49, 19, 28, 11, 104], ⟨237, true, (43003/250000)⟩⟩, ⟨.polynomial 0, [13, 109, 22], ⟨35, true, (750989/1000000)⟩⟩, ⟨.polynomial 41, [87, 10, 97], ⟨37, false, (70947/200000)⟩⟩]
def state25 : List Endpoint := [⟨37, false, (70947/200000)⟩, ⟨35, true, (750989/1000000)⟩, ⟨237, true, (43003/250000)⟩, ⟨37, true, (224131/1000000)⟩, ⟨27, true, (31473/200000)⟩, ⟨478, true, (133273/1000000)⟩, ⟨127, true, (44817/125000)⟩, ⟨467, true, (127683/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨37, false, (70947/200000)⟩, ⟨35, true, (750989/1000000)⟩, ⟨237, true, (43003/250000)⟩, ⟨37, true, (224131/1000000)⟩, ⟨27, true, (31473/200000)⟩, ⟨478, true, (133273/1000000)⟩, ⟨127, true, (44817/125000)⟩, ⟨467, true, (127683/1000000)⟩, ⟨368, true, (112307/1000000)⟩, ⟨346, true, (8111/20000)⟩, ⟨67, true, (21321/200000)⟩, ⟨369, false, (444143/1000000)⟩, ⟨256, false, (365193/1000000)⟩, ⟨236, true, (188399/1000000)⟩, ⟨36, true, (186179/1000000)⟩, ⟨679, true, (156213/1000000)⟩, ⟨579, true, (199127/1000000)⟩, ⟨456, true, (60273/250000)⟩, ⟨68, false, (297501/1000000)⟩, ⟨36, false, (307783/1000000)⟩, ⟨567, true, (15171/62500)⟩, ⟨367, true, (33577/250000)⟩, ⟨356, true, (47181/100000)⟩, ⟨169, true, (63007/500000)⟩, ⟨569, true, (161773/1000000)⟩, ⟨125, true, (426547/1000000)⟩, ⟨25, true, (350011/1000000)⟩, ⟨47, true, (158093/1000000)⟩, ⟨369, true, (43877/200000)⟩, ⟨15, true, (38981/250000)⟩, ⟨78, true, (162703/1000000)⟩, ⟨257, true, (194037/1000000)⟩, ⟨358, true, (103703/1000000)⟩, ⟨578, true, (147199/1000000)⟩, ⟨568, false, (149049/250000)⟩, ⟨356, false, (147291/250000)⟩, ⟨456, false, (428443/1000000)⟩, ⟨139, false, (160264349707/250000000000)⟩, ⟨359, false, (640091/1000000)⟩, ⟨135, false, (872593/1000000)⟩, ⟨129, false, (115630213677/250000000000)⟩, ⟨125, false, (402792831273/500000000000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨48, false, (364959/500000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨39, false, (411252069419/500000000000)⟩, ⟨13, false, (318460668687/500000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨25, false, (153787013121/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (117484201087/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (288423/500000)⟩, ⟨345, true, (127407/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (288423/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 36, 39, 41, 42, 44, 46, 50, 52, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [50, 3, 60], ⟨57, false, (277731/500000)⟩⟩, ⟨.polynomial 67, [15, 71, 29], ⟨39, true, (124641/250000)⟩⟩, ⟨.polynomial 1, [76, 75, 19], ⟨45, true, (106773/250000)⟩⟩, ⟨.polynomial 42, [30, 33, 8], ⟨48, true, (454069/1000000)⟩⟩, ⟨.polynomial 68, [77, 14, 24], ⟨57, true, (442341/1000000)⟩⟩, ⟨.polynomial 69, [0, 35, 38], ⟨58, true, (752243/1000000)⟩⟩, ⟨.polynomial 44, [16, 76, 21], ⟨79, true, (177909/500000)⟩⟩, ⟨.polynomial 78, [9, 38, 67], ⟨235, true, (459049/1000000)⟩⟩]
def state26 : List Endpoint := [⟨235, true, (459049/1000000)⟩, ⟨79, true, (177909/500000)⟩, ⟨58, true, (752243/1000000)⟩, ⟨57, true, (442341/1000000)⟩, ⟨48, true, (454069/1000000)⟩, ⟨45, true, (106773/250000)⟩, ⟨39, true, (124641/250000)⟩, ⟨57, false, (277731/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 46, [21, 74, 67], ⟨123, true, (374399/1000000)⟩⟩, ⟨.polynomial 47, [75, 74, 32], ⟨129, true, (156007/500000)⟩⟩, ⟨.polynomial 48, [70, 67, 26], ⟨359, true, (385127/1000000)⟩⟩, ⟨.polynomial 49, [18, 16, 65], ⟨468, true, (88489/250000)⟩⟩, ⟨.polynomial 79, [38, 22, 16, 85, 11], ⟨26, true, (93521/1000000)⟩⟩, ⟨.polynomial 4, [87, 7, 9, 86, 60], ⟨68, true, (182583/1000000)⟩⟩, ⟨.polynomial 52, [89, 46, 15, 83, 57], ⟨38, true, (106667/1000000)⟩⟩, ⟨.polynomial 80, [16, 77, 0, 79, 66], ⟨358, true, (104017/1000000)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (104017/1000000)⟩, ⟨38, true, (106667/1000000)⟩, ⟨68, true, (182583/1000000)⟩, ⟨26, true, (93521/1000000)⟩, ⟨468, true, (88489/250000)⟩, ⟨359, true, (385127/1000000)⟩, ⟨129, true, (156007/500000)⟩, ⟨123, true, (374399/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [1, 73, 14, 74, 16], ⟨389, true, (158671/1000000)⟩⟩, ⟨.polynomial 54, [8, 79, 86, 80, 61], ⟨138, true, (138897/1000000)⟩⟩, ⟨.polynomial 81, [19, 74, 15, 2, 63], ⟨345, true, (130559/1000000)⟩⟩, ⟨.polynomial 56, [20, 74, 48, 8, 58], ⟨59, true, (74429/500000)⟩⟩, ⟨.polynomial 82, [15, 9, 0, 80, 70], ⟨579, true, (26387/125000)⟩⟩, ⟨.polynomial 83, [13, 76, 46, 10, 60], ⟨259, true, (47437/200000)⟩⟩, ⟨.polynomial 70, [96, 44, 95, 31, 58], ⟨36, true, (47611/250000)⟩⟩, ⟨.polynomial 70, [97, 45, 96, 32, 42], ⟨456, true, (265103/1000000)⟩⟩]
def state28 : List Endpoint := [⟨456, true, (265103/1000000)⟩, ⟨36, true, (47611/250000)⟩, ⟨259, true, (47437/200000)⟩, ⟨579, true, (26387/125000)⟩, ⟨59, true, (74429/500000)⟩, ⟨345, true, (130559/1000000)⟩, ⟨138, true, (138897/1000000)⟩, ⟨389, true, (158671/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [19, 82, 54, 84, 24], ⟨578, true, (79311/500000)⟩⟩, ⟨.polynomial 11, [10, 81, 19, 87, 71], ⟨358, true, (21887/200000)⟩⟩, ⟨.polynomial 71, [1, 100, 31, 99, 82, 36, 44], ⟨457, true, (31143/250000)⟩⟩, ⟨.polynomial 16, [88, 92, 82, 40, 16, 93, 39], ⟨139, true, (147823/500000)⟩⟩, ⟨.polynomial 16, [89, 93, 83, 41, 17, 94, 65], ⟨256, true, (168421/1000000)⟩⟩, ⟨.polynomial 59, [10, 33, 26, 31, 30, 96, 80], ⟨257, true, (204279/1000000)⟩⟩, ⟨.polynomial 18, [40, 4, 84, 31, 16, 90, 65], ⟨78, true, (83583/500000)⟩⟩, ⟨.polynomial 19, [99, 91, 37, 12, 98, 92, 74], ⟨147, true, (208119/1000000)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (208119/1000000)⟩, ⟨78, true, (83583/500000)⟩, ⟨257, true, (204279/1000000)⟩, ⟨256, true, (168421/1000000)⟩, ⟨139, true, (147823/500000)⟩, ⟨457, true, (31143/250000)⟩, ⟨358, true, (21887/200000)⟩, ⟨578, true, (79311/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨147, true, (208119/1000000)⟩, ⟨78, true, (83583/500000)⟩, ⟨257, true, (204279/1000000)⟩, ⟨256, true, (168421/1000000)⟩, ⟨139, true, (147823/500000)⟩, ⟨457, true, (31143/250000)⟩, ⟨358, true, (21887/200000)⟩, ⟨578, true, (79311/500000)⟩, ⟨456, true, (265103/1000000)⟩, ⟨36, true, (47611/250000)⟩, ⟨259, true, (47437/200000)⟩, ⟨579, true, (26387/125000)⟩, ⟨59, true, (74429/500000)⟩, ⟨345, true, (130559/1000000)⟩, ⟨138, true, (138897/1000000)⟩, ⟨389, true, (158671/1000000)⟩, ⟨38, true, (106667/1000000)⟩, ⟨68, true, (182583/1000000)⟩, ⟨26, true, (93521/1000000)⟩, ⟨468, true, (88489/250000)⟩, ⟨359, true, (385127/1000000)⟩, ⟨129, true, (156007/500000)⟩, ⟨79, true, (177909/500000)⟩, ⟨57, true, (442341/1000000)⟩, ⟨35, true, (750989/1000000)⟩, ⟨237, true, (43003/250000)⟩, ⟨27, true, (31473/200000)⟩, ⟨478, true, (133273/1000000)⟩, ⟨467, true, (127683/1000000)⟩, ⟨368, true, (112307/1000000)⟩, ⟨67, true, (21321/200000)⟩, ⟨369, false, (444143/1000000)⟩, ⟨236, true, (188399/1000000)⟩, ⟨567, true, (15171/62500)⟩, ⟨367, true, (33577/250000)⟩, ⟨356, true, (47181/100000)⟩, ⟨569, true, (161773/1000000)⟩, ⟨25, true, (350011/1000000)⟩, ⟨568, false, (149049/250000)⟩, ⟨356, false, (147291/250000)⟩, ⟨359, false, (640091/1000000)⟩, ⟨129, false, (115630213677/250000000000)⟩, ⟨125, false, (402792831273/500000000000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨39, false, (411252069419/500000000000)⟩, ⟨13, false, (318460668687/500000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨25, false, (153787013121/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (288423/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 27, 33, 34, 36, 37, 39, 40, 42, 43, 45, 52, 53, 54, 56, 58, 66, 67, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 72, [55, 9, 68, 35, 12, 59, 31], ⟨15, true, (2123/12500)⟩⟩, ⟨.polynomial 62, [56, 33, 22, 36, 11, 60, 43], ⟨369, true, (231869/1000000)⟩⟩, ⟨.polynomial 84, [10, 60, 21, 62, 58, 36, 40], ⟨347, true, (29379/250000)⟩⟩, ⟨.polynomial 24, [75, 8, 27, 68, 40, 0, 47], ⟨47, true, (41117/250000)⟩⟩, ⟨.polynomial 85, [40, 1, 2, 9, 24, 32, 43], ⟨479, true, (164757/1000000)⟩⟩, ⟨.polynomial 25, [29, 59, 65, 22, 28, 34, 43], ⟨37, true, (228951/1000000)⟩⟩, ⟨.polynomial 27, [24, 76, 9], ⟨25, true, (177471/500000)⟩⟩, ⟨.polynomial 86, [25, 74, 70], ⟨29, true, (279521/1000000)⟩⟩]
def state30 : List Endpoint := [⟨29, true, (279521/1000000)⟩, ⟨25, true, (177471/500000)⟩, ⟨37, true, (228951/1000000)⟩, ⟨479, true, (164757/1000000)⟩, ⟨47, true, (41117/250000)⟩, ⟨347, true, (29379/250000)⟩, ⟨369, true, (231869/1000000)⟩, ⟨15, true, (2123/12500)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [2, 4, 5], ⟨34, true, (102187/200000)⟩⟩, ⟨.polynomial 87, [59, 18, 79], ⟨356, false, (589149/1000000)⟩⟩, ⟨.polynomial 74, [4, 33, 70], ⟨35, true, (191073/250000)⟩⟩, ⟨.polynomial 74, [61, 34, 71], ⟨37, false, (84313/250000)⟩⟩, ⟨.polynomial 29, [83, 82, 20], ⟨45, true, (451103/1000000)⟩⟩, ⟨.polynomial 31, [9, 14, 40], ⟨48, true, (464907/1000000)⟩⟩, ⟨.polynomial 88, [60, 15, 21], ⟨57, false, (549421/1000000)⟩⟩, ⟨.polynomial 88, [38, 16, 22], ⟨58, true, (768129/1000000)⟩⟩]
def state31 : List Endpoint := [⟨58, true, (768129/1000000)⟩, ⟨57, false, (549421/1000000)⟩, ⟨48, true, (464907/1000000)⟩, ⟨45, true, (451103/1000000)⟩, ⟨37, false, (84313/250000)⟩, ⟨35, true, (191073/250000)⟩, ⟨356, false, (589149/1000000)⟩, ⟨34, true, (102187/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [41, 81, 13], ⟨234, true, (5977/15625)⟩⟩, ⟨.polynomial 34, [42, 19, 77], ⟨235, true, (469291/1000000)⟩⟩, ⟨.polynomial 66, [15, 75, 13], ⟨349, true, (375273/1000000)⟩⟩, ⟨.polynomial 36, [79, 76, 30], ⟨359, true, (49637/125000)⟩⟩, ⟨.polynomial 89, [53, 27, 74], ⟨568, true, (247179/500000)⟩⟩, ⟨.polynomial 76, [1, 11], ⟨569, true, (168407/1000000)⟩⟩, ⟨.polynomial 90, [35], ⟨135, false, (869441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [76, 26, 93, 41, 91, 44, 78], ⟨169, true, (126111/1000000)⟩⟩]
def state32 : List Endpoint := [⟨169, true, (126111/1000000)⟩, ⟨135, false, (869441/1000000)⟩, ⟨569, true, (168407/1000000)⟩, ⟨568, true, (247179/500000)⟩, ⟨359, true, (49637/125000)⟩, ⟨349, true, (375273/1000000)⟩, ⟨235, true, (469291/1000000)⟩, ⟨234, true, (5977/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 87, 91, 42, 13, 6, 4], ⟨356, true, (490429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 88, 92, 43, 19, 50, 82], ⟨367, true, (138661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [78, 89, 93, 44, 49, 28, 37], ⟨567, true, (128151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [77, 2, 97, 36, 77], ⟨36, false, (72291/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [78, 3, 98, 37, 44, 74], ⟨68, false, (278663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, false⟩, [79, 4, 99, 38, 16, 42], ⟨456, true, (267451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [80, 90, 53, 24, 42, 10], ⟨579, true, (217163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 91, 54, 25, 99, 35, 86], ⟨179, true, (97863/500000)⟩⟩]
def state33 : List Endpoint := [⟨179, true, (97863/500000)⟩, ⟨579, true, (217163/1000000)⟩, ⟨456, true, (267451/1000000)⟩, ⟨68, false, (278663/1000000)⟩, ⟨36, false, (72291/250000)⟩, ⟨567, true, (128151/500000)⟩, ⟨367, true, (138661/1000000)⟩, ⟨356, true, (490429/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨179, true, (97863/500000)⟩, ⟨579, true, (217163/1000000)⟩, ⟨456, true, (267451/1000000)⟩, ⟨68, false, (278663/1000000)⟩, ⟨36, false, (72291/250000)⟩, ⟨567, true, (128151/500000)⟩, ⟨367, true, (138661/1000000)⟩, ⟨356, true, (490429/1000000)⟩, ⟨169, true, (126111/1000000)⟩, ⟨135, false, (869441/1000000)⟩, ⟨569, true, (168407/1000000)⟩, ⟨568, true, (247179/500000)⟩, ⟨359, true, (49637/125000)⟩, ⟨349, true, (375273/1000000)⟩, ⟨235, true, (469291/1000000)⟩, ⟨234, true, (5977/15625)⟩, ⟨58, true, (768129/1000000)⟩, ⟨57, false, (549421/1000000)⟩, ⟨48, true, (464907/1000000)⟩, ⟨37, false, (84313/250000)⟩, ⟨35, true, (191073/250000)⟩, ⟨34, true, (102187/200000)⟩, ⟨29, true, (279521/1000000)⟩, ⟨25, true, (177471/500000)⟩, ⟨479, true, (164757/1000000)⟩, ⟨47, true, (41117/250000)⟩, ⟨347, true, (29379/250000)⟩, ⟨15, true, (2123/12500)⟩, ⟨147, true, (208119/1000000)⟩, ⟨257, true, (204279/1000000)⟩, ⟨256, true, (168421/1000000)⟩, ⟨358, true, (21887/200000)⟩, ⟨578, true, (79311/500000)⟩, ⟨36, true, (47611/250000)⟩, ⟨138, true, (138897/1000000)⟩, ⟨389, true, (158671/1000000)⟩, ⟨468, true, (88489/250000)⟩, ⟨79, true, (177909/500000)⟩, ⟨237, true, (43003/250000)⟩, ⟨27, true, (31473/200000)⟩, ⟨67, true, (21321/200000)⟩, ⟨359, false, (640091/1000000)⟩, ⟨129, false, (115630213677/250000000000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨39, false, (411252069419/500000000000)⟩, ⟨13, false, (318460668687/500000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (288423/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 28, 29, 31, 32, 34, 35, 38, 39, 41, 46, 47, 51, 54, 57, 58, 62, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 58, 66, 33, 37, 56, 0], ⟨679, true, (162091/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [48, 3, 68, 69, 22, 21], ⟨36, true, (96507/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [49, 4, 69, 70, 20, 18], ⟨68, true, (46657/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [50, 5, 70, 71, 72, 18, 17], ⟨236, true, (12111/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [21, 9, 44, 71, 27, 43], ⟨26, true, (47753/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [22, 10, 45, 72, 53, 17, 61], ⟨369, false, (430897/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [52, 17, 3, 73, 56, 37], ⟨356, false, (582173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [53, 18, 4, 74, 53], ⟨568, false, (595581/1000000)⟩⟩]
def state34 : List Endpoint := [⟨568, false, (595581/1000000)⟩, ⟨356, false, (582173/1000000)⟩, ⟨369, false, (430897/1000000)⟩, ⟨26, true, (47753/500000)⟩, ⟨236, true, (12111/62500)⟩, ⟨68, true, (46657/250000)⟩, ⟨36, true, (96507/500000)⟩, ⟨679, true, (162091/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [53, 34, 72, 46, 3, 6, 76], ⟨67, true, (54033/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [51, 17, 71, 72, 24, 70, 22], ⟨346, true, (417781/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [52, 18, 72, 73, 75, 44, 45], ⟨368, true, (115433/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [53, 19, 73, 74, 75, 39, 35], ⟨467, true, (5223/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [5, 17, 18, 71, 72, 67, 48], ⟨478, true, (67343/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [54, 14, 69, 72, 82, 36, 35], ⟨27, true, (79079/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [6, 67, 46, 19, 30, 11], ⟨78, true, (10603/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [7, 68, 47, 20, 29, 11, 80], ⟨237, true, (178597/1000000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (178597/1000000)⟩, ⟨78, true, (10603/62500)⟩, ⟨27, true, (79079/500000)⟩, ⟨478, true, (67343/500000)⟩, ⟨467, true, (5223/40000)⟩, ⟨368, true, (115433/1000000)⟩, ⟨346, true, (417781/1000000)⟩, ⟨67, true, (54033/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨237, true, (178597/1000000)⟩, ⟨78, true, (10603/62500)⟩, ⟨27, true, (79079/500000)⟩, ⟨478, true, (67343/500000)⟩, ⟨467, true, (5223/40000)⟩, ⟨368, true, (115433/1000000)⟩, ⟨346, true, (417781/1000000)⟩, ⟨67, true, (54033/500000)⟩, ⟨568, false, (595581/1000000)⟩, ⟨356, false, (582173/1000000)⟩, ⟨369, false, (430897/1000000)⟩, ⟨26, true, (47753/500000)⟩, ⟨236, true, (12111/62500)⟩, ⟨36, true, (96507/500000)⟩, ⟨679, true, (162091/1000000)⟩, ⟨579, true, (217163/1000000)⟩, ⟨456, true, (267451/1000000)⟩, ⟨68, false, (278663/1000000)⟩, ⟨36, false, (72291/250000)⟩, ⟨567, true, (128151/500000)⟩, ⟨367, true, (138661/1000000)⟩, ⟨356, true, (490429/1000000)⟩, ⟨135, false, (869441/1000000)⟩, ⟨569, true, (168407/1000000)⟩, ⟨37, false, (84313/250000)⟩, ⟨47, true, (41117/250000)⟩, ⟨15, true, (2123/12500)⟩, ⟨257, true, (204279/1000000)⟩, ⟨256, true, (168421/1000000)⟩, ⟨358, true, (21887/200000)⟩, ⟨578, true, (79311/500000)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨45, false, (61444288147/100000000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨34, false, (802099719339/1000000000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 35, 41, 43, 45, 46, 47, 48, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 80, 83, 84, 85] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 5,6, true⟩, [8, 39, 30, 19, 8], ⟨567, false, (343959/1000000)⟩⟩, ⟨.polynomial 91, [12, 49, 29], ⟨25, true, (356927/1000000)⟩⟩, ⟨.polynomial 0, [15, 50, 23], ⟨35, true, (776443/1000000)⟩⟩, ⟨.polynomial 1, [52, 51, 19], ⟨45, true, (453451/1000000)⟩⟩, ⟨.polynomial 42, [29, 5, 7], ⟨48, true, (234401/500000)⟩⟩, ⟨.polynomial 68, [53, 12, 24], ⟨57, true, (57171/125000)⟩⟩, ⟨.polynomial 69, [0, 7, 36], ⟨58, true, (392819/500000)⟩⟩, ⟨.polynomial 69, [41, 8, 37], ⟨57, false, (546939/1000000)⟩⟩]
def state36 : List Endpoint := [⟨57, false, (546939/1000000)⟩, ⟨58, true, (392819/500000)⟩, ⟨57, true, (57171/125000)⟩, ⟨48, true, (234401/500000)⟩, ⟨45, true, (453451/1000000)⟩, ⟨35, true, (776443/1000000)⟩, ⟨25, true, (356927/1000000)⟩, ⟨567, false, (343959/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 78, [8, 35, 52], ⟨235, true, (118969/250000)⟩⟩, ⟨.polynomial 48, [53, 51, 24], ⟨359, true, (403163/1000000)⟩⟩, ⟨.polynomial 49, [14, 13, 49], ⟨468, true, (358261/1000000)⟩⟩, ⟨.polynomial 79, [9, 18, 13, 59, 3], ⟨26, true, (19483/200000)⟩⟩, ⟨.polynomial 4, [61, 5, 7, 60, 47], ⟨68, true, (189867/1000000)⟩⟩, ⟨.polynomial 81, [10, 54, 9, 42, 47], ⟨345, true, (34801/250000)⟩⟩, ⟨.polynomial 56, [11, 54, 40, 4, 36], ⟨59, true, (161807/1000000)⟩⟩, ⟨.polynomial 82, [9, 5, 0, 59, 51], ⟨579, true, (114281/500000)⟩⟩]
def state37 : List Endpoint := [⟨579, true, (114281/500000)⟩, ⟨59, true, (161807/1000000)⟩, ⟨345, true, (34801/250000)⟩, ⟨68, true, (189867/1000000)⟩, ⟨26, true, (19483/200000)⟩, ⟨468, true, (358261/1000000)⟩, ⟨359, true, (403163/1000000)⟩, ⟨235, true, (118969/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 70, [65, 37, 64, 22, 34], ⟨456, true, (58419/200000)⟩⟩, ⟨.polynomial 92, [65, 31, 24, 40, 16], ⟨69, true, (3023/31250)⟩⟩, ⟨.polynomial 93, [30, 41, 64, 39, 28], ⟨256, true, (181581/1000000)⟩⟩, ⟨.polynomial 57, [13, 62, 20, 63, 43], ⟨578, true, (21613/125000)⟩⟩, ⟨.polynomial 94, [14, 59, 27, 0, 19], ⟨78, true, (177987/1000000)⟩⟩, ⟨.polynomial 71, [1, 70, 24, 69, 62, 28, 38], ⟨457, true, (138719/1000000)⟩⟩, ⟨.polynomial 59, [8, 24, 18, 22, 19, 69, 59], ⟨257, true, (218439/1000000)⟩⟩, ⟨.polynomial 84, [6, 66, 12, 67, 64, 43, 31], ⟨347, true, (24641/200000)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (24641/200000)⟩, ⟨257, true, (218439/1000000)⟩, ⟨457, true, (138719/1000000)⟩, ⟨78, true, (177987/1000000)⟩, ⟨578, true, (21613/125000)⟩, ⟨256, true, (181581/1000000)⟩, ⟨69, true, (3023/31250)⟩, ⟨456, true, (58419/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨347, true, (24641/200000)⟩, ⟨257, true, (218439/1000000)⟩, ⟨457, true, (138719/1000000)⟩, ⟨78, true, (177987/1000000)⟩, ⟨578, true, (21613/125000)⟩, ⟨256, true, (181581/1000000)⟩, ⟨69, true, (3023/31250)⟩, ⟨456, true, (58419/200000)⟩, ⟨579, true, (114281/500000)⟩, ⟨68, true, (189867/1000000)⟩, ⟨26, true, (19483/200000)⟩, ⟨235, true, (118969/250000)⟩, ⟨57, true, (57171/125000)⟩, ⟨35, true, (776443/1000000)⟩, ⟨25, true, (356927/1000000)⟩, ⟨237, true, (178597/1000000)⟩, ⟨27, true, (79079/500000)⟩, ⟨478, true, (67343/500000)⟩, ⟨368, true, (115433/1000000)⟩, ⟨67, true, (54033/500000)⟩, ⟨568, false, (595581/1000000)⟩, ⟨356, false, (582173/1000000)⟩, ⟨236, true, (12111/62500)⟩, ⟨248, false, (318459208851/500000000000)⟩, ⟨235, false, (372591/500000)⟩, ⟨234, false, (318456881019/500000000000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨29, false, (54727888029/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 18, 21, 22, 24, 26, 27, 29, 31, 32, 33, 36, 55, 56, 57, 58, 60, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [38, 2, 13, 35, 14, 0, 24], ⟨47, true, (86613/500000)⟩⟩, ⟨.polynomial 25, [14, 30, 33, 10, 13, 19, 21], ⟨37, true, (119767/500000)⟩⟩, ⟨.polynomial 95, [13, 31, 7, 33, 24, 6, 23], ⟨278, true, (162577/1000000)⟩⟩, ⟨.polynomial 27, [13, 39, 8], ⟨25, true, (92999/250000)⟩⟩, ⟨.polynomial 74, [2, 16, 36], ⟨35, true, (394951/500000)⟩⟩, ⟨.polynomial 29, [42, 41, 12], ⟨45, true, (95619/200000)⟩⟩, ⟨.polynomial 31, [5, 9, 23], ⟨48, true, (485899/1000000)⟩⟩, ⟨.polynomial 88, [33, 10, 11], ⟨57, false, (262159/500000)⟩⟩]
def state39 : List Endpoint := [⟨57, false, (262159/500000)⟩, ⟨48, true, (485899/1000000)⟩, ⟨45, true, (95619/200000)⟩, ⟨35, true, (394951/500000)⟩, ⟨25, true, (92999/250000)⟩, ⟨278, true, (162577/1000000)⟩, ⟨37, true, (119767/500000)⟩, ⟨47, true, (86613/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 88, [20, 11, 12], ⟨58, true, (808259/1000000)⟩⟩, ⟨.polynomial 88, [21, 35, 12], ⟨578, false, (119927/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [38, 44, 16, 20, 22, 11, 18], ⟨567, true, (271443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [38, 43, 23, 9, 4, 44, 41], ⟨478, true, (67437/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [4, 1, 31, 48, 8, 28], ⟨26, true, (26181/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [5, 2, 32, 49, 8, 11], ⟨36, true, (205291/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,5, false⟩, [6, 3, 33, 50, 6], ⟨56, false, (144809/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [7, 4, 34, 51, 6, 18], ⟨68, true, (99079/500000)⟩⟩]
def state40 : List Endpoint := [⟨68, true, (99079/500000)⟩, ⟨56, false, (144809/1000000)⟩, ⟨36, true, (205291/1000000)⟩, ⟨26, true, (26181/250000)⟩, ⟨478, true, (67437/500000)⟩, ⟨567, true, (271443/1000000)⟩, ⟨578, false, (119927/500000)⟩, ⟨58, true, (808259/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [8, 5, 35, 52, 42, 6], ⟨568, false, (582127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [42, 17, 52, 32, 4, 3, 54], ⟨67, true, (6979/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [41, 6, 15, 53, 14, 12, 9], ⟨57, true, (462779/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,5, false⟩, [2, 48, 23, 8, 4, 45], ⟨57, false, (518443/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [3, 49, 24, 9, 11, 4], ⟨78, true, (187983/1000000)⟩⟩, ⟨.polynomial 41, [48, 2, 53], ⟨37, false, (158407/500000)⟩⟩, ⟨.polynomial 68, [58, 4, 11], ⟨57, true, (476107/1000000)⟩⟩, ⟨.polynomial 68, [3, 59, 5], ⟨567, false, (313779/1000000)⟩⟩]
def state41 : List Endpoint := [⟨567, false, (313779/1000000)⟩, ⟨57, true, (476107/1000000)⟩, ⟨37, false, (158407/500000)⟩, ⟨78, true, (187983/1000000)⟩, ⟨57, false, (518443/1000000)⟩, ⟨57, true, (462779/1000000)⟩, ⟨67, true, (6979/62500)⟩, ⟨568, false, (582127/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨567, false, (313779/1000000)⟩, ⟨57, true, (476107/1000000)⟩, ⟨37, false, (158407/500000)⟩, ⟨78, true, (187983/1000000)⟩, ⟨67, true, (6979/62500)⟩, ⟨568, false, (582127/1000000)⟩, ⟨567, true, (271443/1000000)⟩, ⟨578, true, (21613/125000)⟩, ⟨58, false, (875209/1000000)⟩, ⟨35, false, (872593/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 6, 7, 13, 28, 50, 51, 53, 55, 56, 60] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 69, [1, 3, 7], ⟨58, true, (418497/500000)⟩⟩, ⟨.polynomial 69, [9, 2, 8], ⟨78, false, (113099/500000)⟩⟩, ⟨.polynomial 69, [10, 3, 5], ⟨578, false, (211119/1000000)⟩⟩, ⟨.polynomial 96, [9, 10, 13], ⟨568, true, (537347/1000000)⟩⟩, ⟨.polynomial 97, [17, 14, 8, 0, 4], ⟨68, true, (54697/250000)⟩⟩, ⟨.polynomial 57, [6, 16, 8, 17, 7], ⟨578, true, (97471/500000)⟩⟩, ⟨.polynomial 94, [7, 16, 10, 0, 4], ⟨567, true, (145991/500000)⟩⟩, ⟨.polynomial 98, [19, 17, 18, 0, 4], ⟨367, true, (42397/250000)⟩⟩]
def state42 : List Endpoint := [⟨367, true, (42397/250000)⟩, ⟨567, true, (145991/500000)⟩, ⟨578, true, (97471/500000)⟩, ⟨68, true, (54697/250000)⟩, ⟨568, true, (537347/1000000)⟩, ⟨578, false, (211119/1000000)⟩, ⟨78, false, (113099/500000)⟩, ⟨58, true, (418497/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 99, [21, 19, 3, 20, 7, 0, 13], ⟨37, true, (293647/1000000)⟩⟩, ⟨.polynomial 74, [18, 0, 21], ⟨57, false, (242973/500000)⟩⟩, ⟨.polynomial 32, [0, 14, 3], ⟨56, false, (823/10000)⟩⟩]
def state43 : List Endpoint := [⟨56, false, (823/10000)⟩, ⟨57, false, (242973/500000)⟩, ⟨37, true, (293647/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  exact false_of_endpoints (index := areaIndex (0,5,6))
    (l := 24) (u := 0) (low := (93/1000)) (high := (823/10000))
    hstate43 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  exact Stage1.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmpp
