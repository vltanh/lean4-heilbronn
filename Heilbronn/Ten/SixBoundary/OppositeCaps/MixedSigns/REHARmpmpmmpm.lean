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

/-! The scalar contradiction of the HA/RE route Rmpmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmpm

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

def facts : List SFact := [Bracket.fact (6,9,0) true, Bracket.fact (7,9,2) true, Bracket.fact (5,7,2) false, Bracket.fact (5,7,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (5,7,0) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((470329/1000000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,2,5) true (171067582710683/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((171067582710683/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-690175889/3150050000))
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
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,7,9⟩
def clause : Clause := [[(-1,[13, 379]), (1,[37, 139]), (-1,[39, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (1,[347, 139]), (-1,[349, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(-1,[137, 249]), (1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (-1,[58, 247]), (1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (1,[147, 239]), (-1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 2 3 9
def clause : Clause := [[(-1,[23, 479]), (1,[239, 47]), (-1,[39, 247]), (-1,[29, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [[(-1,[34, 59]), (1,[35, 49]), (-1,[39, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,4,7,9⟩
def clause : Clause := [[(-1,[34, 379]), (-1,[37, 349]), (1,[39, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 5 3 4 6 9
def clause : Clause := [[(-1,[346, 59]), (1,[469, 35]), (-1,[369, 45]), (-1,[349, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (-1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 7 0 3 4 9
def clause : Clause := [[(1,[34, 279]), (-1,[349, 27]), (-1,[49, 237]), (-1,[39, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (-1,[247, 39]), (1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 1 9 0 3 5 7
def clause : Clause := [[(1,[35, 179]), (-1,[357, 19]), (-1,[57, 139]), (-1,[37, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 8 3 4 7 9
def clause : Clause := [[(1,[347, 689]), (-1,[479, 368]), (-1,[379, 468]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,2,4,5,8⟩
def clause : Clause := [[(1,[24, 58]), (-1,[25, 48]), (-1,[28, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (1,[68, 79]), (-1,[69, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨9,0,2,3,4⟩
def clause : Clause := [[(-1,[29, 349]), (1,[39, 249]), (-1,[49, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 5 2 3 4 9
def clause : Clause := [[(-1,[234, 59]), (-1,[349, 25]), (1,[249, 35]), (-1,[239, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 7 0 4 8 9
def clause : Clause := [[(-1,[48, 379]), (-1,[489, 37]), (1,[89, 347]), (-1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(-1,[56, 78]), (1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C101

namespace C102
def rel : Relation := Relation.six 0 7 2 5 6 9
def clause : Clause := [[(1,[256, 79]), (-1,[569, 27]), (-1,[269, 57]), (-1,[259, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (-1,[56, 468]), (1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [[(-1,[38, 678]), (-1,[68, 378]), (1,[78, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 3 5 6 7 8
def clause : Clause := [[(-1,[567, 38]), (-1,[678, 35]), (-1,[578, 36]), (1,[568, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    signed_clause hs C101.terms (by simpa [C101.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 74, 59], ⟨369, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [14, 68, 61], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [83, 59, 80, 75, 19], ⟨28, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [80, 70, 79, 73, 19], ⟨36, true, (145209/1000000)⟩⟩, ⟨.polynomial 4, [74, 69, 73, 71, 20], ⟨68, true, (68411/500000)⟩⟩, ⟨.polynomial 5, [86, 43, 81, 59, 14], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 6, [0, 46, 78, 47, 26], ⟨389, true, (13283/125000)⟩⟩, ⟨.polynomial 7, [82, 39, 79, 43, 10], ⟨37, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨37, true, (131143/1000000)⟩, ⟨389, true, (13283/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨68, true, (68411/500000)⟩, ⟨36, true, (145209/1000000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨568, false, (138099/200000)⟩, ⟨369, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 49, 62, 50, 18], ⟨138, true, (2279/20000)⟩⟩, ⟨.polynomial 9, [51, 41, 49, 45, 12], ⟨347, true, (104559/1000000)⟩⟩, ⟨.polynomial 10, [75, 39, 74, 40, 26], ⟨589, true, (110667/1000000)⟩⟩, ⟨.polynomial 11, [64, 37, 60, 40, 13], ⟨259, true, (1013/10000)⟩⟩, ⟨.polynomial 12, [55, 38, 51, 41, 14], ⟨359, true, (25831/200000)⟩⟩, ⟨.polynomial 13, [65, 50, 61, 55, 21], ⟨146, true, (149273/1000000)⟩⟩, ⟨.polynomial 14, [66, 40, 60, 45, 19], ⟨149, true, (1583/15625)⟩⟩, ⟨.polynomial 15, [9, 45, 80, 56, 29], ⟨358, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97719/1000000)⟩, ⟨149, true, (1583/15625)⟩, ⟨146, true, (149273/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨259, true, (1013/10000)⟩, ⟨589, true, (110667/1000000)⟩, ⟨347, true, (104559/1000000)⟩, ⟨138, true, (2279/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 5, 73, 46, 29], ⟨489, true, (108863/1000000)⟩⟩, ⟨.polynomial 17, [89, 43, 79, 4, 20], ⟨59, true, (55473/500000)⟩⟩, ⟨.polynomial 18, [43, 99, 63, 94, 6, 14, 35], ⟨256, true, (104727/1000000)⟩⟩, ⟨.polynomial 19, [9, 1, 51, 90, 59, 85, 38], ⟨479, true, (30293/250000)⟩⟩, ⟨.polynomial 20, [56, 70, 52, 72, 55, 71, 30], ⟨179, true, (18103/125000)⟩⟩, ⟨.polynomial 21, [92, 65, 51, 100, 86, 72, 35], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 22, [93, 59, 89, 64, 92, 61, 40], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 23, [93, 58, 82, 65, 91, 60, 41], ⟨469, true, (30653/200000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (30653/200000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨179, true, (18103/125000)⟩, ⟨479, true, (30293/250000)⟩, ⟨256, true, (104727/1000000)⟩, ⟨59, true, (55473/500000)⟩, ⟨489, true, (108863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 60, 85, 63, 90, 61, 42], ⟨567, true, (25411/200000)⟩⟩, ⟨.polynomial 25, [90, 57, 14, 17, 7, 58, 36], ⟨357, true, (50983/500000)⟩⟩, ⟨.polynomial 26, [87, 19, 49, 98, 21, 58, 25], ⟨78, true, (8337/62500)⟩⟩, ⟨.polynomial 27, [79, 59, 74, 67, 78, 62, 34], ⟨147, true, (9553/50000)⟩⟩, ⟨.polynomial 28, [109, 8, 100, 79, 106, 18, 35], ⟨47, true, (139421/1000000)⟩⟩, ⟨.polynomial 29, [105, 52, 13, 90, 23, 4, 42], ⟨367, true, (49047/500000)⟩⟩, ⟨.polynomial 30, [106, 53, 4, 25, 96, 64, 28], ⟨37, true, (75627/500000)⟩⟩, ⟨.polynomial 31, [111, 98, 12], ⟨25, true, (290727/1000000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (290727/1000000)⟩, ⟨37, true, (75627/500000)⟩, ⟨367, true, (49047/500000)⟩, ⟨47, true, (139421/1000000)⟩, ⟨147, true, (9553/50000)⟩, ⟨78, true, (8337/62500)⟩, ⟨357, true, (50983/500000)⟩, ⟨567, true, (25411/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [1, 3, 22], ⟨34, true, (197617/500000)⟩⟩, ⟨.polynomial 33, [103, 100, 10], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 34, [104, 93, 10], ⟨49, true, (67853/200000)⟩⟩, ⟨.polynomial 35, [6, 8, 62], ⟨48, true, (365813/1000000)⟩⟩, ⟨.polynomial 36, [103, 97, 11], ⟨57, true, (62611/200000)⟩⟩, ⟨.polynomial 37, [92, 88, 27], ⟨234, true, (290559/1000000)⟩⟩, ⟨.polynomial 38, [93, 16, 12], ⟨235, true, (2613/8000)⟩⟩, ⟨.polynomial 39, [13, 9, 14], ⟨356, true, (65423/200000)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (65423/200000)⟩, ⟨235, true, (2613/8000)⟩, ⟨234, true, (290559/1000000)⟩, ⟨57, true, (62611/200000)⟩, ⟨48, true, (365813/1000000)⟩, ⟨49, true, (67853/200000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (197617/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨356, true, (65423/200000)⟩, ⟨235, true, (2613/8000)⟩, ⟨234, true, (290559/1000000)⟩, ⟨57, true, (62611/200000)⟩, ⟨48, true, (365813/1000000)⟩, ⟨49, true, (67853/200000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (197617/500000)⟩, ⟨25, true, (290727/1000000)⟩, ⟨37, true, (75627/500000)⟩, ⟨367, true, (49047/500000)⟩, ⟨47, true, (139421/1000000)⟩, ⟨147, true, (9553/50000)⟩, ⟨78, true, (8337/62500)⟩, ⟨357, true, (50983/500000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨179, true, (18103/125000)⟩, ⟨479, true, (30293/250000)⟩, ⟨256, true, (104727/1000000)⟩, ⟨59, true, (55473/500000)⟩, ⟨489, true, (108863/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (1583/15625)⟩, ⟨146, true, (149273/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨589, true, (110667/1000000)⟩, ⟨347, true, (104559/1000000)⟩, ⟨138, true, (2279/20000)⟩, ⟨389, true, (13283/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (145209/1000000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨25, false, (171067582710683/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 72, 73, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 91, 92, 94, 98, 99, 102, 103, 105, 107, 110, 112, 116, 118, 119, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [62, 60, 16], ⟨139, true, (41353/125000)⟩⟩, ⟨.polynomial 41, [11, 61, 54], ⟨369, true, (142047/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [54, 20, 83, 89, 80, 72, 58], ⟨169, true, (5919/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 17, 6, 12, 81, 2, 59], ⟨179, true, (88971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [53, 67, 83, 34, 9, 69, 26], ⟨469, true, (155243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [53, 3, 82, 35, 11, 73, 63], ⟨456, true, (19169/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [54, 66, 82, 15, 86, 27, 31], ⟨578, true, (166121/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [54, 1, 88, 89, 14, 91], ⟨36, true, (153167/1000000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (153167/1000000)⟩, ⟨578, true, (166121/1000000)⟩, ⟨456, true, (19169/100000)⟩, ⟨469, true, (155243/1000000)⟩, ⟨179, true, (88971/500000)⟩, ⟨169, true, (5919/50000)⟩, ⟨369, true, (142047/500000)⟩, ⟨139, true, (41353/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [55, 2, 89, 90, 12, 88], ⟨68, true, (14903/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [56, 3, 90, 91, 97, 11, 10], ⟨236, true, (4801/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [57, 4, 91, 92, 58, 75, 34], ⟨369, false, (550511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [58, 5, 92, 93, 55, 70], ⟨568, false, (616913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [59, 6, 93, 94, 54, 32, 37], ⟨689, false, (7489/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [59, 36, 92, 95, 99, 86, 84], ⟨267, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [58, 7, 27, 17, 102, 15, 89], ⟨237, true, (64277/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [56, 41, 88, 0, 23, 99, 21], ⟨57, true, (363887/1000000)⟩⟩]
def state6 : List Endpoint := [⟨57, true, (363887/1000000)⟩, ⟨237, true, (64277/500000)⟩, ⟨267, true, (28993/250000)⟩, ⟨689, false, (7489/12500)⟩, ⟨568, false, (616913/1000000)⟩, ⟨369, false, (550511/1000000)⟩, ⟨236, true, (4801/31250)⟩, ⟨68, true, (14903/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [57, 42, 89, 1, 103, 8, 98], ⟨67, true, (50739/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [58, 43, 90, 2, 102, 100, 22], ⟨79, true, (10913/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [59, 44, 91, 3, 36, 18, 12], ⟨567, true, (76501/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [60, 45, 92, 4, 88, 17, 14], ⟨679, true, (132051/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [56, 17, 89, 92, 95, 47, 48], ⟨368, true, (19731/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [57, 18, 90, 93, 94, 33, 38], ⟨467, true, (113867/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [11, 2, 82, 32, 88, 79, 42], ⟨478, true, (7953/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [11, 77, 16, 4, 31, 110, 54], ⟨27, true, (1581/12500)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (1581/12500)⟩, ⟨478, true, (7953/62500)⟩, ⟨467, true, (113867/1000000)⟩, ⟨368, true, (19731/200000)⟩, ⟨679, true, (132051/1000000)⟩, ⟨567, true, (76501/500000)⟩, ⟨79, true, (10913/31250)⟩, ⟨67, true, (50739/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨27, true, (1581/12500)⟩, ⟨478, true, (7953/62500)⟩, ⟨467, true, (113867/1000000)⟩, ⟨368, true, (19731/200000)⟩, ⟨679, true, (132051/1000000)⟩, ⟨567, true, (76501/500000)⟩, ⟨79, true, (10913/31250)⟩, ⟨67, true, (50739/500000)⟩, ⟨57, true, (363887/1000000)⟩, ⟨267, true, (28993/250000)⟩, ⟨689, false, (7489/12500)⟩, ⟨568, false, (616913/1000000)⟩, ⟨369, false, (550511/1000000)⟩, ⟨236, true, (4801/31250)⟩, ⟨68, true, (14903/100000)⟩, ⟨36, true, (153167/1000000)⟩, ⟨578, true, (166121/1000000)⟩, ⟨456, true, (19169/100000)⟩, ⟨179, true, (88971/500000)⟩, ⟨235, true, (2613/8000)⟩, ⟨25, true, (290727/1000000)⟩, ⟨367, true, (49047/500000)⟩, ⟨47, true, (139421/1000000)⟩, ⟨357, true, (50983/500000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨59, true, (55473/500000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨347, true, (104559/1000000)⟩, ⟨389, true, (13283/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 25, 32, 34, 35, 38, 39, 43, 47, 48, 50, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 102, 103, 104, 105, 106, 108, 109, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 51, 16, 5, 75, 15, 30], ⟨37, true, (101119/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [12, 52, 17, 6, 73, 15], ⟨78, true, (144751/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [13, 53, 18, 7, 21, 15, 71], ⟨237, true, (28909/200000)⟩⟩, ⟨.polynomial 42, [10, 24], ⟨35, true, (353211/500000)⟩⟩, ⟨.polynomial 43, [11, 25], ⟨39, true, (353211/500000)⟩⟩, ⟨.polynomial 44, [12, 56], ⟨58, true, (43833/62500)⟩⟩, ⟨.polynomial 45, [13, 57], ⟨89, true, (43833/62500)⟩⟩, ⟨.polynomial 46, [6, 29, 35], ⟨34, true, (223109/500000)⟩⟩]
def state8 : List Endpoint := [⟨34, true, (223109/500000)⟩, ⟨89, true, (43833/62500)⟩, ⟨58, true, (43833/62500)⟩, ⟨39, true, (353211/500000)⟩, ⟨35, true, (353211/500000)⟩, ⟨237, true, (28909/200000)⟩, ⟨78, true, (144751/1000000)⟩, ⟨37, true, (101119/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [55, 7, 64], ⟨79, false, (136023/250000)⟩⟩, ⟨.polynomial 48, [83, 82, 26], ⟨45, true, (37769/100000)⟩⟩, ⟨.polynomial 49, [32, 8, 11], ⟨48, true, (20571/50000)⟩⟩, ⟨.polynomial 50, [82, 18, 63], ⟨17, true, (143739/500000)⟩⟩, ⟨.polynomial 51, [9, 36, 35], ⟨235, true, (37817/100000)⟩⟩, ⟨.polynomial 52, [79, 22, 65], ⟨127, true, (75493/250000)⟩⟩, ⟨.polynomial 53, [42, 35, 16], ⟨346, true, (7913/25000)⟩⟩, ⟨.polynomial 54, [73, 71, 33], ⟨139, true, (181971/500000)⟩⟩]
def state9 : List Endpoint := [⟨139, true, (181971/500000)⟩, ⟨346, true, (7913/25000)⟩, ⟨127, true, (75493/250000)⟩, ⟨235, true, (37817/100000)⟩, ⟨17, true, (143739/500000)⟩, ⟨48, true, (20571/50000)⟩, ⟨45, true, (37769/100000)⟩, ⟨79, false, (136023/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [37, 72, 20], ⟨369, true, (64629/200000)⟩⟩, ⟨.polynomial 56, [19, 18, 68], ⟨468, true, (66823/200000)⟩⟩, ⟨.polynomial 57, [23, 34, 69], ⟨568, true, (412123/1000000)⟩⟩, ⟨.polynomial 58, [97, 9, 39, 11, 68], ⟨24, true, (94041/500000)⟩⟩, ⟨.polynomial 2, [98, 13, 96, 50, 67], ⟨28, true, (110019/1000000)⟩⟩, ⟨.polynomial 3, [13, 94, 17, 95, 67], ⟨36, true, (162083/1000000)⟩⟩, ⟨.polynomial 59, [14, 47, 17, 12, 71], ⟨49, true, (180443/500000)⟩⟩, ⟨.polynomial 60, [1, 48, 18, 96, 72], ⟨69, true, (9547/100000)⟩⟩]
def state10 : List Endpoint := [⟨69, true, (9547/100000)⟩, ⟨49, true, (180443/500000)⟩, ⟨36, true, (162083/1000000)⟩, ⟨28, true, (110019/1000000)⟩, ⟨24, true, (94041/500000)⟩, ⟨568, true, (412123/1000000)⟩, ⟨468, true, (66823/200000)⟩, ⟨369, true, (64629/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [23, 0, 19, 31, 15], ⟨36, true, (4181/25000)⟩⟩, ⟨.polynomial 4, [99, 19, 14, 98, 71], ⟨68, true, (156473/1000000)⟩⟩, ⟨.polynomial 62, [104, 55, 21, 95, 63], ⟨38, true, (100373/1000000)⟩⟩, ⟨.polynomial 63, [19, 83, 26, 88, 74], ⟨347, true, (54369/500000)⟩⟩, ⟨.polynomial 6, [1, 89, 23, 90, 78], ⟨389, true, (10859/100000)⟩⟩, ⟨.polynomial 10, [23, 83, 54, 84, 75], ⟨589, true, (114221/1000000)⟩⟩, ⟨.polynomial 15, [3, 85, 24, 92, 74], ⟨358, true, (12377/125000)⟩⟩, ⟨.polynomial 17, [26, 84, 101, 58, 65], ⟨59, true, (112621/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (112621/1000000)⟩, ⟨358, true, (12377/125000)⟩, ⟨589, true, (114221/1000000)⟩, ⟨389, true, (10859/100000)⟩, ⟨347, true, (54369/500000)⟩, ⟨38, true, (100373/1000000)⟩, ⟨68, true, (156473/1000000)⟩, ⟨36, true, (4181/25000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [17, 0, 15, 22, 93, 105, 81], ⟨469, true, (206027/1000000)⟩⟩, ⟨.polynomial 19, [5, 1, 89, 23, 94, 41, 82], ⟨479, true, (78107/500000)⟩⟩, ⟨.polynomial 65, [91, 2, 5, 42, 90, 28, 83], ⟨789, true, (65723/500000)⟩⟩, ⟨.polynomial 66, [31, 100, 62, 112, 3, 48, 82], ⟨256, true, (56599/500000)⟩⟩, ⟨.polynomial 67, [100, 36, 26, 33, 32, 103, 86], ⟨257, true, (163263/1000000)⟩⟩, ⟨.polynomial 68, [98, 37, 14, 34, 32, 104, 87], ⟨279, true, (17897/100000)⟩⟩, ⟨.polynomial 22, [28, 97, 111, 101, 112, 98, 86], ⟨456, true, (101247/500000)⟩⟩, ⟨.polynomial 25, [33, 95, 9, 38, 7, 96, 80], ⟨357, true, (56359/500000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (56359/500000)⟩, ⟨456, true, (101247/500000)⟩, ⟨279, true, (17897/100000)⟩, ⟨257, true, (163263/1000000)⟩, ⟨256, true, (56599/500000)⟩, ⟨789, true, (65723/500000)⟩, ⟨479, true, (78107/500000)⟩, ⟨469, true, (206027/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [20, 96, 107, 35, 40, 101, 77], ⟨47, true, (75907/500000)⟩⟩, ⟨.polynomial 26, [48, 12, 92, 36, 15, 97, 53], ⟨78, true, (165789/1000000)⟩⟩, ⟨.polynomial 27, [110, 98, 28, 103, 109, 26, 79], ⟨147, true, (104529/500000)⟩⟩, ⟨.polynomial 70, [3, 113, 51, 27, 42, 96, 92], ⟨179, true, (184513/1000000)⟩⟩, ⟨.polynomial 29, [40, 95, 13, 51, 17, 49, 87], ⟨367, true, (103939/1000000)⟩⟩, ⟨.polynomial 71, [11, 48, 101, 27, 106, 96, 55], ⟨347, true, (115787/1000000)⟩⟩, ⟨.polynomial 72, [124, 62, 33, 4, 66, 103, 95], ⟨278, true, (30001/250000)⟩⟩, ⟨.polynomial 31, [124, 120, 11], ⟨25, true, (149599/500000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (149599/500000)⟩, ⟨278, true, (30001/250000)⟩, ⟨347, true, (115787/1000000)⟩, ⟨367, true, (103939/1000000)⟩, ⟨179, true, (184513/1000000)⟩, ⟨147, true, (104529/500000)⟩, ⟨78, true, (165789/1000000)⟩, ⟨47, true, (75907/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨25, true, (149599/500000)⟩, ⟨278, true, (30001/250000)⟩, ⟨347, true, (115787/1000000)⟩, ⟨367, true, (103939/1000000)⟩, ⟨179, true, (184513/1000000)⟩, ⟨147, true, (104529/500000)⟩, ⟨78, true, (165789/1000000)⟩, ⟨47, true, (75907/500000)⟩, ⟨357, true, (56359/500000)⟩, ⟨456, true, (101247/500000)⟩, ⟨279, true, (17897/100000)⟩, ⟨257, true, (163263/1000000)⟩, ⟨256, true, (56599/500000)⟩, ⟨789, true, (65723/500000)⟩, ⟨479, true, (78107/500000)⟩, ⟨469, true, (206027/1000000)⟩, ⟨59, true, (112621/1000000)⟩, ⟨358, true, (12377/125000)⟩, ⟨589, true, (114221/1000000)⟩, ⟨389, true, (10859/100000)⟩, ⟨38, true, (100373/1000000)⟩, ⟨36, true, (4181/25000)⟩, ⟨69, true, (9547/100000)⟩, ⟨28, true, (110019/1000000)⟩, ⟨568, true, (412123/1000000)⟩, ⟨468, true, (66823/200000)⟩, ⟨127, true, (75493/250000)⟩, ⟨17, true, (143739/500000)⟩, ⟨79, false, (136023/250000)⟩, ⟨58, true, (43833/62500)⟩, ⟨39, true, (353211/500000)⟩, ⟨35, true, (353211/500000)⟩, ⟨237, true, (28909/200000)⟩, ⟨37, true, (101119/500000)⟩, ⟨27, true, (1581/12500)⟩, ⟨478, true, (7953/62500)⟩, ⟨679, true, (132051/1000000)⟩, ⟨567, true, (76501/500000)⟩, ⟨79, true, (10913/31250)⟩, ⟨67, true, (50739/500000)⟩, ⟨57, true, (363887/1000000)⟩, ⟨689, false, (7489/12500)⟩, ⟨568, false, (616913/1000000)⟩, ⟨369, false, (550511/1000000)⟩, ⟨578, true, (166121/1000000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 27, 29, 30, 34, 36, 39, 42, 43, 44, 45, 47, 48, 49, 52, 53, 54, 55, 56, 58, 59, 60, 64, 74, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [90, 22, 81], ⟨29, true, (28147/100000)⟩⟩, ⟨.polynomial 33, [90, 89, 10], ⟨45, true, (194247/500000)⟩⟩, ⟨.polynomial 34, [91, 24, 17], ⟨49, true, (394497/1000000)⟩⟩, ⟨.polynomial 35, [10, 9, 38], ⟨48, true, (444851/1000000)⟩⟩, ⟨.polynomial 74, [63, 10, 48], ⟨57, false, (108917/200000)⟩⟩, ⟨.polynomial 37, [37, 88, 7], ⟨234, true, (88333/250000)⟩⟩, ⟨.polynomial 38, [38, 17, 14], ⟨235, true, (210263/500000)⟩⟩, ⟨.polynomial 39, [15, 10, 44], ⟨356, true, (369659/1000000)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (369659/1000000)⟩, ⟨235, true, (210263/500000)⟩, ⟨234, true, (88333/250000)⟩, ⟨57, false, (108917/200000)⟩, ⟨48, true, (444851/1000000)⟩, ⟨49, true, (394497/1000000)⟩, ⟨45, true, (194247/500000)⟩, ⟨29, true, (28147/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [82, 80, 12], ⟨139, true, (370513/1000000)⟩⟩, ⟨.polynomial 41, [12, 81, 45], ⟨369, true, (32899/100000)⟩⟩, ⟨.polynomial 75, [77, 46, 23], ⟨689, true, (356497/1000000)⟩⟩, ⟨.polynomial 76, [38, 6], ⟨15, true, (134441/1000000)⟩⟩, ⟨.polynomial 77, [37, 53], ⟨489, true, (3461/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [78, 5, 101, 34, 43, 29], ⟨69, true, (96443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 6, 102, 35, 100, 5, 83], ⟨169, true, (24489/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 23, 55, 48, 101, 6, 84], ⟨179, true, (52053/250000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (52053/250000)⟩, ⟨169, true, (24489/200000)⟩, ⟨69, true, (96443/1000000)⟩, ⟨489, true, (3461/25000)⟩, ⟨15, true, (134441/1000000)⟩, ⟨689, true, (356497/1000000)⟩, ⟨369, true, (32899/100000)⟩, ⟨139, true, (370513/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [80, 91, 103, 37, 32, 62, 85], ⟨569, true, (100859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [80, 7, 3, 38, 15, 97, 87], ⟨456, true, (212329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [81, 90, 56, 51, 83, 34], ⟨57, false, (67631/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [82, 91, 57, 52, 15, 97, 6], ⟨478, true, (71467/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [83, 92, 58, 53, 49, 37, 38], ⟨578, true, (169417/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [83, 3, 109, 110, 17, 50], ⟨68, true, (80587/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [84, 4, 110, 111, 113, 16, 15], ⟨236, true, (10979/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [85, 5, 111, 112, 80, 10, 41], ⟨689, false, (297231/500000)⟩⟩]
def state16 : List Endpoint := [⟨689, false, (297231/500000)⟩, ⟨236, true, (10979/62500)⟩, ⟨68, true, (80587/500000)⟩, ⟨578, true, (169417/1000000)⟩, ⟨478, true, (71467/500000)⟩, ⟨57, false, (67631/125000)⟩, ⟨456, true, (212329/1000000)⟩, ⟨569, true, (100859/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [85, 69, 111, 113, 58, 107, 50], ⟨267, true, (62723/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [84, 4, 31, 65, 116, 18, 110], ⟨237, true, (154951/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [54, 62, 12, 65, 59, 56], ⟨36, true, (167601/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [84, 16, 13, 5, 25, 98, 97], ⟨456, true, (106593/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [84, 30, 111, 2, 28, 59, 26], ⟨57, true, (75509/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [85, 31, 112, 3, 119, 2, 118], ⟨67, true, (12939/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [86, 32, 113, 4, 29, 60, 27], ⟨79, true, (183943/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [87, 33, 114, 5, 112, 21, 46], ⟨679, true, (152789/1000000)⟩⟩]
def state17 : List Endpoint := [⟨679, true, (152789/1000000)⟩, ⟨79, true, (183943/500000)⟩, ⟨67, true, (12939/125000)⟩, ⟨57, true, (75509/200000)⟩, ⟨456, true, (106593/500000)⟩, ⟨36, true, (167601/1000000)⟩, ⟨237, true, (154951/1000000)⟩, ⟨267, true, (62723/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨679, true, (152789/1000000)⟩, ⟨79, true, (183943/500000)⟩, ⟨67, true, (12939/125000)⟩, ⟨57, true, (75509/200000)⟩, ⟨456, true, (106593/500000)⟩, ⟨36, true, (167601/1000000)⟩, ⟨267, true, (62723/500000)⟩, ⟨689, false, (297231/500000)⟩, ⟨236, true, (10979/62500)⟩, ⟨578, true, (169417/1000000)⟩, ⟨478, true, (71467/500000)⟩, ⟨57, false, (67631/125000)⟩, ⟨569, true, (100859/1000000)⟩, ⟨179, true, (52053/250000)⟩, ⟨169, true, (24489/200000)⟩, ⟨69, true, (96443/1000000)⟩, ⟨489, true, (3461/25000)⟩, ⟨15, true, (134441/1000000)⟩, ⟨235, true, (210263/500000)⟩, ⟨25, true, (149599/500000)⟩, ⟨278, true, (30001/250000)⟩, ⟨347, true, (115787/1000000)⟩, ⟨367, true, (103939/1000000)⟩, ⟨147, true, (104529/500000)⟩, ⟨78, true, (165789/1000000)⟩, ⟨47, true, (75907/500000)⟩, ⟨357, true, (56359/500000)⟩, ⟨279, true, (17897/100000)⟩, ⟨257, true, (163263/1000000)⟩, ⟨256, true, (56599/500000)⟩, ⟨789, true, (65723/500000)⟩, ⟨479, true, (78107/500000)⟩, ⟨469, true, (206027/1000000)⟩, ⟨59, true, (112621/1000000)⟩, ⟨589, true, (114221/1000000)⟩, ⟨389, true, (10859/100000)⟩, ⟨38, true, (100373/1000000)⟩, ⟨28, true, (110019/1000000)⟩, ⟨568, true, (412123/1000000)⟩, ⟨35, true, (353211/500000)⟩, ⟨568, false, (616913/1000000)⟩, ⟨369, false, (550511/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 25, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 55, 56, 63, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [48, 10, 20, 79, 29, 4, 38], ⟨567, true, (347/2000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [48, 15, 78, 79, 80, 24, 32], ⟨467, true, (24527/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [42, 65, 11, 1, 21, 88, 39], ⟨27, true, (12887/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [43, 66, 12, 2, 42, 8, 39], ⟨37, true, (210197/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [44, 67, 13, 3, 22, 12, 85], ⟨237, true, (6603/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [45, 68, 14, 4, 39, 12], ⟨789, false, (160221/500000)⟩⟩, ⟨.polynomial 42, [8, 28], ⟨35, true, (714301/1000000)⟩⟩, ⟨.polynomial 43, [9, 29], ⟨39, true, (714301/1000000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (714301/1000000)⟩, ⟨35, true, (714301/1000000)⟩, ⟨789, false, (160221/500000)⟩, ⟨237, true, (6603/40000)⟩, ⟨37, true, (210197/1000000)⟩, ⟨27, true, (12887/100000)⟩, ⟨467, true, (24527/200000)⟩, ⟨567, true, (347/2000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 45, [10, 71], ⟨89, true, (351681/500000)⟩⟩, ⟨.polynomial 78, [95, 24, 86], ⟨29, true, (282443/1000000)⟩⟩, ⟨.polynomial 47, [69, 6, 78], ⟨79, false, (536133/1000000)⟩⟩, ⟨.polynomial 48, [96, 95, 15], ⟨45, true, (199593/500000)⟩⟩, ⟨.polynomial 49, [37, 36, 22], ⟨48, true, (460537/1000000)⟩⟩, ⟨.polynomial 79, [98, 28, 45], ⟨49, true, (39547/100000)⟩⟩, ⟨.polynomial 80, [17, 38, 23], ⟨58, true, (712751/1000000)⟩⟩, ⟨.polynomial 50, [98, 17, 79], ⟨17, true, (36189/125000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (36189/125000)⟩, ⟨58, true, (712751/1000000)⟩, ⟨49, true, (39547/100000)⟩, ⟨48, true, (460537/1000000)⟩, ⟨45, true, (199593/500000)⟩, ⟨79, false, (536133/1000000)⟩, ⟨29, true, (282443/1000000)⟩, ⟨89, true, (351681/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 81, [11, 95, 37], ⟨234, true, (186931/500000)⟩⟩, ⟨.polynomial 51, [12, 45, 43], ⟨235, true, (13783/31250)⟩⟩, ⟨.polynomial 82, [13, 45, 86], ⟨239, true, (87409/200000)⟩⟩, ⟨.polynomial 52, [97, 25, 83], ⟨127, true, (155723/500000)⟩⟩, ⟨.polynomial 83, [98, 97, 34], ⟨129, true, (61689/200000)⟩⟩, ⟨.polynomial 53, [42, 43, 19], ⟨346, true, (342361/1000000)⟩⟩, ⟨.polynomial 54, [92, 90, 35], ⟨139, true, (98553/250000)⟩⟩, ⟨.polynomial 56, [21, 33, 86], ⟨468, true, (358569/1000000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (358569/1000000)⟩, ⟨139, true, (98553/250000)⟩, ⟨346, true, (342361/1000000)⟩, ⟨129, true, (61689/200000)⟩, ⟨127, true, (155723/500000)⟩, ⟨239, true, (87409/200000)⟩, ⟨235, true, (13783/31250)⟩, ⟨234, true, (186931/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [23, 33, 87], ⟨568, true, (435917/1000000)⟩⟩, ⟨.polynomial 84, [88, 25, 55], ⟨689, true, (75447/200000)⟩⟩, ⟨.polynomial 2, [113, 17, 16, 62, 85], ⟨28, true, (11171/100000)⟩⟩, ⟨.polynomial 85, [46, 14, 0, 15, 82], ⟨24, true, (52021/250000)⟩⟩, ⟨.polynomial 86, [21, 30, 24, 112, 39], ⟨36, true, (43197/250000)⟩⟩, ⟨.polynomial 60, [0, 62, 21, 113, 90], ⟨69, true, (12249/125000)⟩⟩, ⟨.polynomial 61, [26, 0, 22, 32, 19], ⟨36, true, (17633/100000)⟩⟩, ⟨.polynomial 87, [33, 22, 1, 55, 20], ⟨68, true, (166101/1000000)⟩⟩]
def state21 : List Endpoint := [⟨68, true, (166101/1000000)⟩, ⟨36, true, (17633/100000)⟩, ⟨69, true, (12249/125000)⟩, ⟨36, true, (43197/250000)⟩, ⟨24, true, (52021/250000)⟩, ⟨28, true, (11171/100000)⟩, ⟨689, true, (75447/200000)⟩, ⟨568, true, (435917/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [119, 67, 24, 113, 81], ⟨38, true, (101633/1000000)⟩⟩, ⟨.polynomial 6, [0, 106, 25, 107, 95], ⟨389, true, (109843/1000000)⟩⟩, ⟨.polynomial 10, [19, 100, 67, 101, 92], ⟨589, true, (116063/1000000)⟩⟩, ⟨.polynomial 15, [2, 102, 20, 109, 91], ⟨358, true, (50291/500000)⟩⟩, ⟨.polynomial 88, [26, 109, 22, 17, 95], ⟨249, true, (9023/31250)⟩⟩, ⟨.polynomial 17, [29, 102, 119, 79, 83], ⟨59, true, (113683/1000000)⟩⟩, ⟨.polynomial 89, [1, 103, 17, 104, 82], ⟨259, true, (59041/500000)⟩⟩, ⟨.polynomial 90, [22, 1, 112, 58, 20, 27, 100], ⟨249, true, (331541/1000000)⟩⟩]
def state22 : List Endpoint := [⟨249, true, (331541/1000000)⟩, ⟨259, true, (59041/500000)⟩, ⟨59, true, (113683/1000000)⟩, ⟨249, true, (9023/31250)⟩, ⟨358, true, (50291/500000)⟩, ⟨589, true, (116063/1000000)⟩, ⟨389, true, (109843/1000000)⟩, ⟨38, true, (101633/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨249, true, (331541/1000000)⟩, ⟨259, true, (59041/500000)⟩, ⟨59, true, (113683/1000000)⟩, ⟨358, true, (50291/500000)⟩, ⟨589, true, (116063/1000000)⟩, ⟨389, true, (109843/1000000)⟩, ⟨38, true, (101633/1000000)⟩, ⟨68, true, (166101/1000000)⟩, ⟨36, true, (17633/100000)⟩, ⟨69, true, (12249/125000)⟩, ⟨24, true, (52021/250000)⟩, ⟨28, true, (11171/100000)⟩, ⟨689, true, (75447/200000)⟩, ⟨568, true, (435917/1000000)⟩, ⟨468, true, (358569/1000000)⟩, ⟨139, true, (98553/250000)⟩, ⟨346, true, (342361/1000000)⟩, ⟨127, true, (155723/500000)⟩, ⟨235, true, (13783/31250)⟩, ⟨17, true, (36189/125000)⟩, ⟨58, true, (712751/1000000)⟩, ⟨49, true, (39547/100000)⟩, ⟨48, true, (460537/1000000)⟩, ⟨45, true, (199593/500000)⟩, ⟨79, false, (536133/1000000)⟩, ⟨39, true, (714301/1000000)⟩, ⟨35, true, (714301/1000000)⟩, ⟨789, false, (160221/500000)⟩, ⟨237, true, (6603/40000)⟩, ⟨37, true, (210197/1000000)⟩, ⟨27, true, (12887/100000)⟩, ⟨567, true, (347/2000)⟩, ⟨679, true, (152789/1000000)⟩, ⟨79, true, (183943/500000)⟩, ⟨67, true, (12939/125000)⟩, ⟨57, true, (75509/200000)⟩, ⟨689, false, (297231/500000)⟩, ⟨236, true, (10979/62500)⟩, ⟨578, true, (169417/1000000)⟩, ⟨478, true, (71467/500000)⟩, ⟨569, true, (100859/1000000)⟩, ⟨489, true, (3461/25000)⟩, ⟨15, true, (134441/1000000)⟩, ⟨25, true, (149599/500000)⟩, ⟨347, true, (115787/1000000)⟩, ⟨369, false, (550511/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 47, 48, 49, 50, 52, 56, 57, 59, 61, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 91, [79, 88, 75, 23, 16, 42, 65], ⟨146, true, (37767/250000)⟩⟩, ⟨.polynomial 19, [45, 3, 73, 24, 78, 36, 66], ⟨479, true, (1307/8000)⟩⟩, ⟨.polynomial 65, [75, 4, 7, 37, 74, 22, 67], ⟨789, true, (67501/500000)⟩⟩, ⟨.polynomial 66, [29, 84, 49, 93, 5, 40, 66], ⟨256, true, (469/4000)⟩⟩, ⟨.polynomial 67, [84, 34, 27, 32, 30, 87, 70], ⟨257, true, (7123/40000)⟩⟩, ⟨.polynomial 68, [82, 35, 26, 33, 30, 88, 71], ⟨279, true, (39263/200000)⟩⟩, ⟨.polynomial 92, [28, 78, 47, 35, 27, 79, 63], ⟨347, true, (62013/500000)⟩⟩, ⟨.polynomial 25, [27, 79, 11, 36, 9, 80, 64], ⟨357, true, (57761/500000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (57761/500000)⟩, ⟨347, true, (62013/500000)⟩, ⟨279, true, (39263/200000)⟩, ⟨257, true, (7123/40000)⟩, ⟨256, true, (469/4000)⟩, ⟨789, true, (67501/500000)⟩, ⟨479, true, (1307/8000)⟩, ⟨146, true, (37767/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [18, 80, 91, 33, 38, 85, 61], ⟨47, true, (156039/1000000)⟩⟩, ⟨.polynomial 26, [43, 14, 76, 34, 16, 81, 54], ⟨78, true, (169383/1000000)⟩⟩, ⟨.polynomial 27, [94, 82, 27, 87, 93, 25, 63], ⟨147, true, (215893/1000000)⟩⟩, ⟨.polynomial 29, [37, 78, 14, 45, 17, 42, 70], ⟨367, true, (107787/1000000)⟩⟩, ⟨.polynomial 93, [35, 24, 83, 21, 34, 52, 71], ⟨469, true, (235197/1000000)⟩⟩, ⟨.polynomial 72, [104, 51, 31, 3, 56, 86, 78], ⟨278, true, (33739/250000)⟩⟩, ⟨.polynomial 31, [104, 102, 10], ⟨25, true, (1213/4000)⟩⟩, ⟨.polynomial 73, [105, 24, 96], ⟨29, true, (35499/125000)⟩⟩]
def state24 : List Endpoint := [⟨29, true, (35499/125000)⟩, ⟨25, true, (1213/4000)⟩, ⟨278, true, (33739/250000)⟩, ⟨469, true, (235197/1000000)⟩, ⟨367, true, (107787/1000000)⟩, ⟨147, true, (215893/1000000)⟩, ⟨78, true, (169383/1000000)⟩, ⟨47, true, (156039/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 34, [105, 25, 3], ⟨49, true, (426189/1000000)⟩⟩, ⟨.polynomial 35, [8, 7, 56], ⟨48, true, (117089/250000)⟩⟩, ⟨.polynomial 74, [77, 8, 56], ⟨57, false, (107539/200000)⟩⟩, ⟨.polynomial 74, [54, 9, 57], ⟨58, true, (143269/200000)⟩⟩, ⟨.polynomial 74, [55, 79, 10], ⟨578, false, (329567/1000000)⟩⟩, ⟨.polynomial 37, [49, 104, 14], ⟨234, true, (382101/1000000)⟩⟩, ⟨.polynomial 38, [50, 17, 14], ⟨235, true, (28667/62500)⟩⟩, ⟨.polynomial 39, [15, 11, 54], ⟨356, true, (396809/1000000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (396809/1000000)⟩, ⟨235, true, (28667/62500)⟩, ⟨234, true, (382101/1000000)⟩, ⟨578, false, (329567/1000000)⟩, ⟨58, true, (143269/200000)⟩, ⟨57, false, (107539/200000)⟩, ⟨48, true, (117089/250000)⟩, ⟨49, true, (426189/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [12, 96, 56], ⟨369, true, (44197/125000)⟩⟩, ⟨.polynomial 75, [92, 57, 22], ⟨689, true, (380791/1000000)⟩⟩, ⟨.polynomial 76, [45, 7], ⟨15, true, (68671/500000)⟩⟩, ⟨.polynomial 77, [41, 63], ⟨489, true, (30041/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [93, 4, 116, 36, 53, 30], ⟨69, true, (4933/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 5, 117, 37, 115, 44, 98], ⟨169, true, (124959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [95, 22, 65, 59, 93, 76], ⟨379, false, (7673/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [96, 23, 66, 60, 117, 46, 100], ⟨179, true, (44549/200000)⟩⟩]
def state26 : List Endpoint := [⟨179, true, (44549/200000)⟩, ⟨379, false, (7673/31250)⟩, ⟨169, true, (124959/1000000)⟩, ⟨69, true, (4933/50000)⟩, ⟨489, true, (30041/200000)⟩, ⟨15, true, (68671/500000)⟩, ⟨689, true, (380791/1000000)⟩, ⟨369, true, (44197/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [95, 7, 3, 40, 55, 112, 102], ⟨456, true, (225569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [96, 105, 66, 62, 98, 35], ⟨57, false, (265701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [97, 106, 67, 63, 16, 112, 6], ⟨478, true, (37229/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [98, 107, 68, 64, 15, 38, 39], ⟨578, true, (172687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [98, 3, 124, 125, 127, 14, 13], ⟨236, true, (185073/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [98, 36, 124, 126, 67, 120, 54], ⟨267, true, (15897/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [4, 69, 72, 126, 18, 28], ⟨68, true, (8459/50000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [5, 70, 73, 127, 102, 85, 8], ⟨369, false, (13669/25000)⟩⟩]
def state27 : List Endpoint := [⟨369, false, (13669/25000)⟩, ⟨68, true, (8459/50000)⟩, ⟨267, true, (15897/125000)⟩, ⟨236, true, (185073/1000000)⟩, ⟨578, true, (172687/1000000)⟩, ⟨478, true, (37229/250000)⟩, ⟨57, false, (265701/500000)⟩, ⟨456, true, (225569/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨369, false, (13669/25000)⟩, ⟨68, true, (8459/50000)⟩, ⟨267, true, (15897/125000)⟩, ⟨236, true, (185073/1000000)⟩, ⟨578, true, (172687/1000000)⟩, ⟨478, true, (37229/250000)⟩, ⟨57, false, (265701/500000)⟩, ⟨179, true, (44549/200000)⟩, ⟨169, true, (124959/1000000)⟩, ⟨69, true, (4933/50000)⟩, ⟨489, true, (30041/200000)⟩, ⟨15, true, (68671/500000)⟩, ⟨689, true, (380791/1000000)⟩, ⟨369, true, (44197/125000)⟩, ⟨235, true, (28667/62500)⟩, ⟨578, false, (329567/1000000)⟩, ⟨49, true, (426189/1000000)⟩, ⟨29, true, (35499/125000)⟩, ⟨25, true, (1213/4000)⟩, ⟨278, true, (33739/250000)⟩, ⟨469, true, (235197/1000000)⟩, ⟨367, true, (107787/1000000)⟩, ⟨147, true, (215893/1000000)⟩, ⟨78, true, (169383/1000000)⟩, ⟨47, true, (156039/1000000)⟩, ⟨347, true, (62013/500000)⟩, ⟨279, true, (39263/200000)⟩, ⟨256, true, (469/4000)⟩, ⟨789, true, (67501/500000)⟩, ⟨479, true, (1307/8000)⟩, ⟨249, true, (331541/1000000)⟩, ⟨259, true, (59041/500000)⟩, ⟨59, true, (113683/1000000)⟩, ⟨358, true, (50291/500000)⟩, ⟨589, true, (116063/1000000)⟩, ⟨389, true, (109843/1000000)⟩, ⟨38, true, (101633/1000000)⟩, ⟨28, true, (11171/100000)⟩, ⟨568, true, (435917/1000000)⟩, ⟨468, true, (358569/1000000)⟩, ⟨45, true, (199593/500000)⟩, ⟨79, false, (536133/1000000)⟩, ⟨39, true, (714301/1000000)⟩, ⟨35, true, (714301/1000000)⟩, ⟨789, false, (160221/500000)⟩, ⟨237, true, (6603/40000)⟩, ⟨37, true, (210197/1000000)⟩, ⟨567, true, (347/2000)⟩, ⟨679, true, (152789/1000000)⟩, ⟨67, true, (12939/125000)⟩, ⟨359, true, (25831/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 51, 53, 54, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [6, 47, 49, 91, 63, 15], ⟨568, false, (122009/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [7, 48, 50, 92, 62, 35, 45], ⟨689, false, (7323/12500)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [43, 50, 11, 51, 48, 44], ⟨36, true, (176591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [64, 15, 12, 4, 43, 78, 77], ⟨456, true, (226021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [64, 29, 90, 49, 22, 47, 44], ⟨57, true, (385167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [65, 30, 91, 50, 98, 2, 97], ⟨67, true, (52389/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [66, 31, 92, 51, 23, 48, 22], ⟨79, true, (380193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [67, 32, 93, 52, 91, 20, 27], ⟨679, true, (41321/250000)⟩⟩]
def state28 : List Endpoint := [⟨679, true, (41321/250000)⟩, ⟨79, true, (380193/1000000)⟩, ⟨67, true, (52389/500000)⟩, ⟨57, true, (385167/1000000)⟩, ⟨456, true, (226021/1000000)⟩, ⟨36, true, (176591/1000000)⟩, ⟨689, false, (7323/12500)⟩, ⟨568, false, (122009/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [66, 87, 93, 11, 39, 58, 81], ⟨569, true, (25407/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [65, 14, 28, 95, 36, 5, 47], ⟨567, true, (36879/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [65, 18, 94, 95, 96, 32, 39], ⟨467, true, (31237/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [11, 3, 87, 32, 93, 50, 21], ⟨478, true, (18681/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [11, 83, 16, 2, 30, 105, 49], ⟨27, true, (130707/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [12, 84, 17, 3, 56, 10, 49], ⟨37, true, (216251/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [13, 85, 18, 4, 28, 17, 102], ⟨237, true, (174809/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [14, 86, 19, 5, 49, 13], ⟨789, false, (150879/500000)⟩⟩]
def state29 : List Endpoint := [⟨789, false, (150879/500000)⟩, ⟨237, true, (174809/1000000)⟩, ⟨37, true, (216251/1000000)⟩, ⟨27, true, (130707/1000000)⟩, ⟨478, true, (18681/125000)⟩, ⟨467, true, (31237/250000)⟩, ⟨567, true, (36879/200000)⟩, ⟨569, true, (25407/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨789, false, (150879/500000)⟩, ⟨237, true, (174809/1000000)⟩, ⟨37, true, (216251/1000000)⟩, ⟨27, true, (130707/1000000)⟩, ⟨478, true, (18681/125000)⟩, ⟨467, true, (31237/250000)⟩, ⟨567, true, (36879/200000)⟩, ⟨569, true, (25407/250000)⟩, ⟨679, true, (41321/250000)⟩, ⟨79, true, (380193/1000000)⟩, ⟨67, true, (52389/500000)⟩, ⟨57, true, (385167/1000000)⟩, ⟨456, true, (226021/1000000)⟩, ⟨689, false, (7323/12500)⟩, ⟨369, false, (13669/25000)⟩, ⟨267, true, (15897/125000)⟩, ⟨236, true, (185073/1000000)⟩, ⟨578, true, (172687/1000000)⟩, ⟨57, false, (265701/500000)⟩, ⟨179, true, (44549/200000)⟩, ⟨169, true, (124959/1000000)⟩, ⟨69, true, (4933/50000)⟩, ⟨489, true, (30041/200000)⟩, ⟨15, true, (68671/500000)⟩, ⟨25, true, (1213/4000)⟩, ⟨469, true, (235197/1000000)⟩, ⟨367, true, (107787/1000000)⟩, ⟨78, true, (169383/1000000)⟩, ⟨47, true, (156039/1000000)⟩, ⟨347, true, (62013/500000)⟩, ⟨279, true, (39263/200000)⟩, ⟨789, true, (67501/500000)⟩, ⟨249, true, (331541/1000000)⟩, ⟨59, true, (113683/1000000)⟩, ⟨358, true, (50291/500000)⟩, ⟨389, true, (109843/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 34, 36, 37, 39, 40, 41, 42, 44, 46, 48, 49, 51, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 42, [10, 26], ⟨35, true, (143883/200000)⟩⟩, ⟨.polynomial 43, [11, 27], ⟨39, true, (143883/200000)⟩⟩, ⟨.polynomial 78, [79, 23, 70], ⟨29, true, (14233/50000)⟩⟩, ⟨.polynomial 47, [54, 12, 63], ⟨37, false, (366137/1000000)⟩⟩, ⟨.polynomial 47, [55, 6, 64], ⟨79, false, (530079/1000000)⟩⟩, ⟨.polynomial 48, [81, 80, 17], ⟨45, true, (412021/1000000)⟩⟩, ⟨.polynomial 49, [34, 33, 10], ⟨48, true, (47487/100000)⟩⟩, ⟨.polynomial 79, [83, 28, 32], ⟨49, true, (426857/1000000)⟩⟩]
def state30 : List Endpoint := [⟨49, true, (426857/1000000)⟩, ⟨48, true, (47487/100000)⟩, ⟨45, true, (412021/1000000)⟩, ⟨79, false, (530079/1000000)⟩, ⟨37, false, (366137/1000000)⟩, ⟨29, true, (14233/50000)⟩, ⟨39, true, (143883/200000)⟩, ⟨35, true, (143883/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 80, [19, 35, 25], ⟨58, true, (727237/1000000)⟩⟩, ⟨.polynomial 50, [83, 19, 65], ⟨17, true, (145389/500000)⟩⟩, ⟨.polynomial 81, [11, 80, 39], ⟨234, true, (78367/200000)⟩⟩, ⟨.polynomial 82, [12, 41, 71], ⟨239, true, (116031/250000)⟩⟩, ⟨.polynomial 52, [81, 27, 68], ⟨127, true, (39147/125000)⟩⟩, ⟨.polynomial 83, [82, 81, 33], ⟨129, true, (310959/1000000)⟩⟩, ⟨.polynomial 53, [43, 40, 19], ⟨346, true, (356761/1000000)⟩⟩, ⟨.polynomial 54, [77, 75, 34], ⟨139, true, (81749/200000)⟩⟩]
def state31 : List Endpoint := [⟨139, true, (81749/200000)⟩, ⟨346, true, (356761/1000000)⟩, ⟨129, true, (310959/1000000)⟩, ⟨127, true, (39147/125000)⟩, ⟨239, true, (116031/250000)⟩, ⟨234, true, (78367/200000)⟩, ⟨17, true, (145389/500000)⟩, ⟨58, true, (727237/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [21, 20, 71], ⟨468, true, (91849/250000)⟩⟩, ⟨.polynomial 84, [72, 25, 48], ⟨689, true, (196643/500000)⟩⟩, ⟨.polynomial 86, [17, 28, 20, 93, 36], ⟨36, true, (89847/500000)⟩⟩, ⟨.polynomial 60, [0, 52, 17, 94, 72], ⟨69, true, (99639/1000000)⟩⟩, ⟨.polynomial 61, [22, 0, 18, 30, 15], ⟨36, true, (182851/1000000)⟩⟩, ⟨.polynomial 94, [96, 48, 12, 31, 39], ⟨68, true, (86517/500000)⟩⟩, ⟨.polynomial 62, [100, 57, 20, 94, 63], ⟨38, true, (102419/1000000)⟩⟩, ⟨.polynomial 6, [0, 88, 21, 89, 77], ⟨389, true, (110647/1000000)⟩⟩]
def state32 : List Endpoint := [⟨389, true, (110647/1000000)⟩, ⟨38, true, (102419/1000000)⟩, ⟨68, true, (86517/500000)⟩, ⟨36, true, (182851/1000000)⟩, ⟨69, true, (99639/1000000)⟩, ⟨36, true, (89847/500000)⟩, ⟨689, true, (196643/500000)⟩, ⟨468, true, (91849/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 95, [23, 83, 18, 58, 71], ⟨345, true, (61807/500000)⟩⟩, ⟨.polynomial 10, [16, 83, 58, 84, 75], ⟨589, true, (118249/1000000)⟩⟩, ⟨.polynomial 12, [1, 83, 90, 84, 64], ⟨359, true, (16147/125000)⟩⟩, ⟨.polynomial 96, [54, 87, 36, 88, 23], ⟨789, true, (69797/500000)⟩⟩, ⟨.polynomial 15, [5, 87, 19, 94, 76], ⟨358, true, (102469/1000000)⟩⟩, ⟨.polynomial 17, [27, 86, 102, 2, 68], ⟨59, true, (183/1600)⟩⟩, ⟨.polynomial 89, [62, 87, 16, 88, 67], ⟨259, true, (31761/250000)⟩⟩, ⟨.polynomial 97, [96, 88, 15, 89, 68], ⟨359, true, (129483/1000000)⟩⟩]
def state33 : List Endpoint := [⟨359, true, (129483/1000000)⟩, ⟨259, true, (31761/250000)⟩, ⟨59, true, (183/1600)⟩, ⟨358, true, (102469/1000000)⟩, ⟨789, true, (69797/500000)⟩, ⟨359, true, (16147/125000)⟩, ⟨589, true, (118249/1000000)⟩, ⟨345, true, (61807/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 90, [21, 2, 97, 56, 20, 26, 85], ⟨249, true, (22153/62500)⟩⟩, ⟨.polynomial 91, [100, 108, 96, 27, 18, 56, 86], ⟨146, true, (7791/50000)⟩⟩, ⟨.polynomial 19, [63, 4, 94, 28, 99, 45, 87], ⟨479, true, (42011/250000)⟩⟩, ⟨.polynomial 66, [34, 103, 3, 112, 5, 51, 86], ⟨256, true, (1491/12500)⟩⟩, ⟨.polynomial 67, [11, 39, 30, 37, 35, 106, 90], ⟨257, true, (93149/500000)⟩⟩, ⟨.polynomial 68, [102, 40, 29, 38, 35, 107, 91], ⟨279, true, (52161/250000)⟩⟩, ⟨.polynomial 92, [31, 98, 60, 40, 30, 99, 83], ⟨347, true, (2074/15625)⟩⟩, ⟨.polynomial 25, [30, 99, 13, 41, 9, 100, 84], ⟨357, true, (118473/1000000)⟩⟩]
def state34 : List Endpoint := [⟨357, true, (118473/1000000)⟩, ⟨347, true, (2074/15625)⟩, ⟨279, true, (52161/250000)⟩, ⟨257, true, (93149/500000)⟩, ⟨256, true, (1491/12500)⟩, ⟨479, true, (42011/250000)⟩, ⟨146, true, (7791/50000)⟩, ⟨249, true, (22153/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨357, true, (118473/1000000)⟩, ⟨347, true, (2074/15625)⟩, ⟨279, true, (52161/250000)⟩, ⟨257, true, (93149/500000)⟩, ⟨256, true, (1491/12500)⟩, ⟨479, true, (42011/250000)⟩, ⟨146, true, (7791/50000)⟩, ⟨249, true, (22153/62500)⟩, ⟨359, true, (129483/1000000)⟩, ⟨259, true, (31761/250000)⟩, ⟨59, true, (183/1600)⟩, ⟨358, true, (102469/1000000)⟩, ⟨789, true, (69797/500000)⟩, ⟨589, true, (118249/1000000)⟩, ⟨345, true, (61807/500000)⟩, ⟨389, true, (110647/1000000)⟩, ⟨38, true, (102419/1000000)⟩, ⟨68, true, (86517/500000)⟩, ⟨36, true, (182851/1000000)⟩, ⟨69, true, (99639/1000000)⟩, ⟨689, true, (196643/500000)⟩, ⟨468, true, (91849/250000)⟩, ⟨139, true, (81749/200000)⟩, ⟨127, true, (39147/125000)⟩, ⟨17, true, (145389/500000)⟩, ⟨48, true, (47487/100000)⟩, ⟨45, true, (412021/1000000)⟩, ⟨79, false, (530079/1000000)⟩, ⟨29, true, (14233/50000)⟩, ⟨39, true, (143883/200000)⟩, ⟨35, true, (143883/200000)⟩, ⟨789, false, (150879/500000)⟩, ⟨237, true, (174809/1000000)⟩, ⟨37, true, (216251/1000000)⟩, ⟨27, true, (130707/1000000)⟩, ⟨567, true, (36879/200000)⟩, ⟨569, true, (25407/250000)⟩, ⟨679, true, (41321/250000)⟩, ⟨79, true, (380193/1000000)⟩, ⟨67, true, (52389/500000)⟩, ⟨57, true, (385167/1000000)⟩, ⟨689, false, (7323/12500)⟩, ⟨369, false, (13669/25000)⟩, ⟨578, true, (172687/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 30, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 49, 50, 51, 53, 54, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 26, [39, 15, 63, 29, 17, 68, 42], ⟨78, true, (173003/1000000)⟩⟩, ⟨.polynomial 27, [80, 69, 24, 74, 79, 23, 50], ⟨147, true, (109127/500000)⟩⟩, ⟨.polynomial 28, [88, 7, 31, 80, 30, 3, 51], ⟨47, true, (159787/1000000)⟩⟩, ⟨.polynomial 29, [33, 66, 14, 42, 19, 38, 58], ⟨367, true, (110129/1000000)⟩⟩, ⟨.polynomial 93, [30, 24, 71, 23, 29, 40, 59], ⟨469, true, (250507/1000000)⟩⟩, ⟨.polynomial 31, [90, 88, 9], ⟨25, true, (954/3125)⟩⟩, ⟨.polynomial 73, [91, 25, 82], ⟨29, true, (285639/1000000)⟩⟩, ⟨.polynomial 98, [40, 47, 7], ⟨35, true, (719891/1000000)⟩⟩]
def state35 : List Endpoint := [⟨35, true, (719891/1000000)⟩, ⟨29, true, (285639/1000000)⟩, ⟨25, true, (954/3125)⟩, ⟨469, true, (250507/1000000)⟩, ⟨367, true, (110129/1000000)⟩, ⟨47, true, (159787/1000000)⟩, ⟨147, true, (109127/500000)⟩, ⟨78, true, (173003/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 34, [92, 27, 3], ⟨49, true, (221573/500000)⟩⟩, ⟨.polynomial 74, [64, 8, 52], ⟨57, false, (106161/200000)⟩⟩, ⟨.polynomial 74, [50, 9, 53], ⟨58, true, (730857/1000000)⟩⟩, ⟨.polynomial 74, [51, 66, 10], ⟨578, false, (12733/40000)⟩⟩, ⟨.polynomial 37, [44, 90, 13], ⟨234, true, (80109/200000)⟩⟩, ⟨.polynomial 38, [45, 16, 13], ⟨235, true, (23979/50000)⟩⟩, ⟨.polynomial 39, [14, 10, 49], ⟨356, true, (412997/1000000)⟩⟩, ⟨.polynomial 41, [11, 83, 52], ⟨369, true, (368413/1000000)⟩⟩]
def state36 : List Endpoint := [⟨369, true, (368413/1000000)⟩, ⟨356, true, (412997/1000000)⟩, ⟨235, true, (23979/50000)⟩, ⟨234, true, (80109/200000)⟩, ⟨578, false, (12733/40000)⟩, ⟨58, true, (730857/1000000)⟩, ⟨57, false, (106161/200000)⟩, ⟨49, true, (221573/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 75, [79, 53, 28], ⟨689, true, (198939/500000)⟩⟩, ⟨.polynomial 76, [41, 7], ⟨15, true, (139901/1000000)⟩⟩, ⟨.polynomial 77, [39, 59], ⟨489, true, (156999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [80, 4, 102, 37, 48, 29], ⟨69, true, (100193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 5, 103, 38, 101, 42, 85], ⟨169, true, (126501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [82, 21, 61, 54, 80, 29], ⟨379, false, (231467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 22, 62, 55, 103, 44, 87], ⟨179, true, (231751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [82, 7, 3, 41, 49, 37, 89], ⟨456, true, (59171/250000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (59171/250000)⟩, ⟨179, true, (231751/1000000)⟩, ⟨379, false, (231467/1000000)⟩, ⟨169, true, (126501/1000000)⟩, ⟨69, true, (100193/1000000)⟩, ⟨489, true, (156999/1000000)⟩, ⟨15, true, (139901/1000000)⟩, ⟨689, true, (198939/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [83, 92, 62, 57, 85, 34], ⟨57, false, (262041/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [84, 93, 63, 58, 14, 36, 38], ⟨578, true, (176161/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [84, 2, 109, 110, 112, 13, 12], ⟨236, true, (190607/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [84, 33, 109, 111, 61, 105, 50], ⟨267, true, (31999/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [3, 63, 67, 111, 17, 27], ⟨68, true, (176817/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [4, 64, 68, 112, 88, 37, 7], ⟨369, false, (537771/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [5, 65, 69, 113, 85, 18], ⟨568, false, (602211/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [6, 66, 70, 114, 84, 44, 62], ⟨689, false, (57563/100000)⟩⟩]
def state38 : List Endpoint := [⟨689, false, (57563/100000)⟩, ⟨568, false, (602211/1000000)⟩, ⟨369, false, (537771/1000000)⟩, ⟨68, true, (176817/1000000)⟩, ⟨267, true, (31999/250000)⟩, ⟨236, true, (190607/1000000)⟩, ⟨578, true, (176161/1000000)⟩, ⟨57, false, (262041/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 0,3, false⟩, [59, 69, 12, 71, 65, 61], ⟨36, true, (183077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [86, 16, 13, 4, 59, 100, 99], ⟨456, true, (237817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [87, 46, 72, 33, 60, 101, 100], ⟨457, true, (2247/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [87, 36, 113, 67, 29, 27, 61], ⟨57, true, (15679/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [88, 37, 114, 68, 121, 3, 120], ⟨67, true, (26423/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [89, 38, 115, 69, 30, 66, 28], ⟨79, true, (388481/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [90, 39, 116, 70, 42, 23, 4], ⟨567, true, (3001/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [91, 40, 117, 71, 115, 23, 34], ⟨679, true, (173527/1000000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (173527/1000000)⟩, ⟨567, true, (3001/15625)⟩, ⟨79, true, (388481/1000000)⟩, ⟨67, true, (26423/250000)⟩, ⟨57, true, (15679/40000)⟩, ⟨457, true, (2247/15625)⟩, ⟨456, true, (237817/1000000)⟩, ⟨36, true, (183077/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨679, true, (173527/1000000)⟩, ⟨567, true, (3001/15625)⟩, ⟨79, true, (388481/1000000)⟩, ⟨67, true, (26423/250000)⟩, ⟨57, true, (15679/40000)⟩, ⟨457, true, (2247/15625)⟩, ⟨456, true, (237817/1000000)⟩, ⟨36, true, (183077/1000000)⟩, ⟨689, false, (57563/100000)⟩, ⟨568, false, (602211/1000000)⟩, ⟨369, false, (537771/1000000)⟩, ⟨267, true, (31999/250000)⟩, ⟨236, true, (190607/1000000)⟩, ⟨578, true, (176161/1000000)⟩, ⟨57, false, (262041/500000)⟩, ⟨179, true, (231751/1000000)⟩, ⟨169, true, (126501/1000000)⟩, ⟨69, true, (100193/1000000)⟩, ⟨489, true, (156999/1000000)⟩, ⟨15, true, (139901/1000000)⟩, ⟨235, true, (23979/50000)⟩, ⟨29, true, (285639/1000000)⟩, ⟨25, true, (954/3125)⟩, ⟨469, true, (250507/1000000)⟩, ⟨367, true, (110129/1000000)⟩, ⟨47, true, (159787/1000000)⟩, ⟨147, true, (109127/500000)⟩, ⟨78, true, (173003/1000000)⟩, ⟨357, true, (118473/1000000)⟩, ⟨347, true, (2074/15625)⟩, ⟨279, true, (52161/250000)⟩, ⟨479, true, (42011/250000)⟩, ⟨249, true, (22153/62500)⟩, ⟨359, true, (129483/1000000)⟩, ⟨259, true, (31761/250000)⟩, ⟨59, true, (183/1600)⟩, ⟨358, true, (102469/1000000)⟩, ⟨789, true, (69797/500000)⟩, ⟨589, true, (118249/1000000)⟩, ⟨38, true, (102419/1000000)⟩, ⟨468, true, (91849/250000)⟩, ⟨39, true, (143883/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 21, 22, 26, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 47, 48, 49, 50, 51, 52, 53, 56, 61, 69, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [48, 69, 75, 12, 34, 33, 63], ⟨569, true, (51469/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [47, 17, 75, 76, 77, 27, 32], ⟨467, true, (126111/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [12, 2, 68, 26, 86, 85, 23], ⟨27, true, (2649/20000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [13, 3, 69, 27, 75, 43, 21], ⟨478, true, (153559/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [13, 65, 17, 5, 24, 16, 82], ⟨237, true, (45313/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [14, 66, 18, 6, 43, 13], ⟨789, false, (35611/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [14, 43, 6, 67, 13, 45, 47], ⟨37, true, (110831/500000)⟩⟩, ⟨.polynomial 43, [10, 31], ⟨39, true, (722671/1000000)⟩⟩]
def state40 : List Endpoint := [⟨39, true, (722671/1000000)⟩, ⟨37, true, (110831/500000)⟩, ⟨789, false, (35611/125000)⟩, ⟨237, true, (45313/250000)⟩, ⟨478, true, (153559/1000000)⟩, ⟨27, true, (2649/20000)⟩, ⟨467, true, (126111/1000000)⟩, ⟨569, true, (51469/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 99, [1, 12, 36], ⟨35, true, (73211/100000)⟩⟩, ⟨.polynomial 47, [66, 11, 75], ⟨37, false, (357849/1000000)⟩⟩, ⟨.polynomial 47, [67, 3, 76], ⟨79, false, (131167/250000)⟩⟩, ⟨.polynomial 48, [93, 92, 17], ⟨45, true, (423817/1000000)⟩⟩, ⟨.polynomial 49, [37, 39, 8], ⟨48, true, (486349/1000000)⟩⟩, ⟨.polynomial 79, [95, 30, 36], ⟨49, true, (4437/10000)⟩⟩, ⟨.polynomial 80, [18, 41, 27], ⟨58, true, (741139/1000000)⟩⟩, ⟨.polynomial 81, [10, 91, 44], ⟨234, true, (101747/250000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (101747/250000)⟩, ⟨58, true, (741139/1000000)⟩, ⟨49, true, (4437/10000)⟩, ⟨48, true, (486349/1000000)⟩, ⟨45, true, (423817/1000000)⟩, ⟨79, false, (131167/250000)⟩, ⟨37, false, (357849/1000000)⟩, ⟨35, true, (73211/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 82, [11, 46, 82], ⟨239, true, (30181/62500)⟩⟩, ⟨.polynomial 52, [92, 28, 79], ⟨127, true, (78499/250000)⟩⟩, ⟨.polynomial 83, [93, 92, 34], ⟨129, true, (312501/1000000)⟩⟩, ⟨.polynomial 53, [48, 43, 17], ⟨346, true, (23061/62500)⟩⟩, ⟨.polynomial 54, [88, 86, 35], ⟨139, true, (417751/1000000)⟩⟩, ⟨.polynomial 56, [19, 17, 82], ⟨468, true, (37267/100000)⟩⟩, ⟨.polynomial 84, [83, 22, 59], ⟨689, true, (406121/1000000)⟩⟩, ⟨.polynomial 86, [14, 26, 16, 104, 37], ⟨36, true, (186979/1000000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (186979/1000000)⟩, ⟨689, true, (406121/1000000)⟩, ⟨468, true, (37267/100000)⟩, ⟨139, true, (417751/1000000)⟩, ⟨346, true, (23061/62500)⟩, ⟨129, true, (312501/1000000)⟩, ⟨127, true, (78499/250000)⟩, ⟨239, true, (30181/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 60, [0, 59, 16, 105, 83], ⟨69, true, (101077/1000000)⟩⟩, ⟨.polynomial 61, [18, 0, 17, 28, 14], ⟨36, true, (188281/1000000)⟩⟩, ⟨.polynomial 94, [107, 53, 11, 29, 40], ⟨68, true, (36033/200000)⟩⟩, ⟨.polynomial 5, [111, 63, 18, 105, 76], ⟨38, true, (103077/1000000)⟩⟩, ⟨.polynomial 6, [0, 99, 20, 100, 88], ⟨389, true, (22241/200000)⟩⟩, ⟨.polynomial 95, [20, 94, 17, 65, 82], ⟨345, true, (127227/1000000)⟩⟩, ⟨.polynomial 10, [15, 94, 65, 95, 86], ⟨589, true, (120301/1000000)⟩⟩, ⟨.polynomial 12, [1, 94, 101, 95, 75], ⟨359, true, (129891/1000000)⟩⟩]
def state43 : List Endpoint := [⟨359, true, (129891/1000000)⟩, ⟨589, true, (120301/1000000)⟩, ⟨345, true, (127227/1000000)⟩, ⟨389, true, (22241/200000)⟩, ⟨38, true, (103077/1000000)⟩, ⟨68, true, (36033/200000)⟩, ⟨36, true, (188281/1000000)⟩, ⟨69, true, (101077/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨359, true, (129891/1000000)⟩, ⟨589, true, (120301/1000000)⟩, ⟨345, true, (127227/1000000)⟩, ⟨389, true, (22241/200000)⟩, ⟨38, true, (103077/1000000)⟩, ⟨68, true, (36033/200000)⟩, ⟨36, true, (188281/1000000)⟩, ⟨69, true, (101077/1000000)⟩, ⟨689, true, (406121/1000000)⟩, ⟨468, true, (37267/100000)⟩, ⟨139, true, (417751/1000000)⟩, ⟨346, true, (23061/62500)⟩, ⟨129, true, (312501/1000000)⟩, ⟨127, true, (78499/250000)⟩, ⟨239, true, (30181/62500)⟩, ⟨234, true, (101747/250000)⟩, ⟨58, true, (741139/1000000)⟩, ⟨49, true, (4437/10000)⟩, ⟨48, true, (486349/1000000)⟩, ⟨45, true, (423817/1000000)⟩, ⟨37, false, (357849/1000000)⟩, ⟨35, true, (73211/100000)⟩, ⟨39, true, (722671/1000000)⟩, ⟨37, true, (110831/500000)⟩, ⟨789, false, (35611/125000)⟩, ⟨237, true, (45313/250000)⟩, ⟨27, true, (2649/20000)⟩, ⟨569, true, (51469/500000)⟩, ⟨679, true, (173527/1000000)⟩, ⟨567, true, (3001/15625)⟩, ⟨79, true, (388481/1000000)⟩, ⟨67, true, (26423/250000)⟩, ⟨57, true, (15679/40000)⟩, ⟨457, true, (2247/15625)⟩, ⟨689, false, (57563/100000)⟩, ⟨369, false, (537771/1000000)⟩, ⟨578, true, (176161/1000000)⟩, ⟨489, true, (156999/1000000)⟩, ⟨15, true, (139901/1000000)⟩, ⟨25, true, (954/3125)⟩, ⟨78, true, (173003/1000000)⟩, ⟨347, true, (2074/15625)⟩, ⟨249, true, (22153/62500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 40, 42, 45, 50, 51, 54, 59, 61, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 96, [40, 67, 30, 68, 20], ⟨789, true, (145921/1000000)⟩⟩, ⟨.polynomial 15, [5, 67, 17, 73, 56], ⟨358, true, (104267/1000000)⟩⟩, ⟨.polynomial 17, [24, 66, 81, 2, 48], ⟨59, true, (11491/100000)⟩⟩, ⟨.polynomial 89, [45, 67, 15, 68, 47], ⟨259, true, (65939/500000)⟩⟩, ⟨.polynomial 97, [75, 68, 14, 69, 48], ⟨359, true, (2051/15625)⟩⟩, ⟨.polynomial 18, [32, 89, 79, 26, 1, 11, 63], ⟨256, true, (30527/250000)⟩⟩, ⟨.polynomial 90, [21, 3, 77, 45, 20, 25, 66], ⟨249, true, (372567/1000000)⟩⟩, ⟨.polynomial 91, [80, 88, 77, 26, 18, 45, 67], ⟨146, true, (160063/1000000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (160063/1000000)⟩, ⟨249, true, (372567/1000000)⟩, ⟨256, true, (30527/250000)⟩, ⟨359, true, (2051/15625)⟩, ⟨259, true, (65939/500000)⟩, ⟨59, true, (11491/100000)⟩, ⟨358, true, (104267/1000000)⟩, ⟨789, true, (145921/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 19, [49, 5, 75, 27, 79, 40, 68], ⟨479, true, (21553/125000)⟩⟩, ⟨.polynomial 67, [11, 35, 28, 34, 30, 85, 70], ⟨257, true, (194307/1000000)⟩⟩, ⟨.polynomial 68, [81, 36, 27, 35, 32, 86, 71], ⟨279, true, (108247/500000)⟩⟩, ⟨.polynomial 92, [29, 78, 48, 34, 28, 79, 63], ⟨347, true, (69193/500000)⟩⟩, ⟨.polynomial 25, [28, 79, 13, 35, 9, 80, 64], ⟨357, true, (60627/500000)⟩⟩, ⟨.polynomial 26, [44, 16, 75, 35, 18, 80, 48], ⟨78, true, (44497/250000)⟩⟩, ⟨.polynomial 27, [91, 81, 27, 85, 90, 24, 62], ⟨147, true, (109817/500000)⟩⟩, ⟨.polynomial 100, [99, 48, 36, 91, 54, 3, 65], ⟨47, true, (164287/1000000)⟩⟩]
def state45 : List Endpoint := [⟨47, true, (164287/1000000)⟩, ⟨147, true, (109817/500000)⟩, ⟨78, true, (44497/250000)⟩, ⟨357, true, (60627/500000)⟩, ⟨347, true, (69193/500000)⟩, ⟨279, true, (108247/500000)⟩, ⟨257, true, (194307/1000000)⟩, ⟨479, true, (21553/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 29, [37, 78, 14, 47, 20, 45, 70], ⟨367, true, (2821/25000)⟩⟩, ⟨.polynomial 93, [36, 25, 83, 24, 35, 44, 71], ⟨469, true, (264217/1000000)⟩⟩, ⟨.polynomial 31, [101, 99, 12], ⟨25, true, (77027/250000)⟩⟩, ⟨.polynomial 73, [102, 26, 93], ⟨29, true, (287077/1000000)⟩⟩, ⟨.polynomial 98, [43, 52, 7], ⟨35, true, (734891/1000000)⟩⟩, ⟨.polynomial 34, [103, 28, 3], ⟨49, true, (229147/500000)⟩⟩, ⟨.polynomial 74, [54, 8, 58], ⟨58, true, (186531/250000)⟩⟩, ⟨.polynomial 74, [55, 77, 9], ⟨578, false, (76633/250000)⟩⟩]
def state46 : List Endpoint := [⟨578, false, (76633/250000)⟩, ⟨58, true, (186531/250000)⟩, ⟨49, true, (229147/500000)⟩, ⟨35, true, (734891/1000000)⟩, ⟨29, true, (287077/1000000)⟩, ⟨25, true, (77027/250000)⟩, ⟨469, true, (264217/1000000)⟩, ⟨367, true, (2821/25000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 37, [49, 100, 12], ⟨234, true, (206319/500000)⟩⟩, ⟨.polynomial 38, [50, 15, 12], ⟨235, true, (496813/1000000)⟩⟩, ⟨.polynomial 39, [13, 9, 55], ⟨356, true, (213079/500000)⟩⟩, ⟨.polynomial 41, [10, 94, 55], ⟨369, true, (379367/1000000)⟩⟩, ⟨.polynomial 75, [90, 56, 27], ⟨689, true, (12889/31250)⟩⟩, ⟨.polynomial 77, [38, 63], ⟨489, true, (40743/250000)⟩⟩, ⟨.polynomial 101, [5], ⟨123, true, (206319/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [91, 4, 112, 37, 53, 28], ⟨69, true, (50681/500000)⟩⟩]
def state47 : List Endpoint := [⟨69, true, (50681/500000)⟩, ⟨123, true, (206319/500000)⟩, ⟨489, true, (40743/250000)⟩, ⟨689, true, (12889/31250)⟩, ⟨369, true, (379367/1000000)⟩, ⟨356, true, (213079/500000)⟩, ⟨235, true, (496813/1000000)⟩, ⟨234, true, (206319/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 5, 113, 38, 111, 42, 96], ⟨169, true, (127457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [93, 20, 65, 56, 91, 28], ⟨379, false, (54629/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [94, 21, 66, 57, 113, 44, 98], ⟨179, true, (238231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [93, 7, 3, 41, 54, 37, 100], ⟨456, true, (123329/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [94, 103, 66, 59, 96, 33], ⟨57, false, (517553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [95, 104, 67, 60, 14, 35, 38], ⟨578, true, (8981/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [95, 2, 119, 120, 122, 13, 12], ⟨236, true, (194731/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [95, 31, 119, 121, 65, 115, 52], ⟨267, true, (3217/25000)⟩⟩]
def state48 : List Endpoint := [⟨267, true, (3217/25000)⟩, ⟨236, true, (194731/1000000)⟩, ⟨578, true, (8981/50000)⟩, ⟨57, false, (517553/1000000)⟩, ⟨456, true, (123329/500000)⟩, ⟨179, true, (238231/1000000)⟩, ⟨379, false, (54629/250000)⟩, ⟨169, true, (127457/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨267, true, (3217/25000)⟩, ⟨236, true, (194731/1000000)⟩, ⟨578, true, (8981/50000)⟩, ⟨57, false, (517553/1000000)⟩, ⟨179, true, (238231/1000000)⟩, ⟨379, false, (54629/250000)⟩, ⟨169, true, (127457/1000000)⟩, ⟨69, true, (50681/500000)⟩, ⟨123, true, (206319/500000)⟩, ⟨489, true, (40743/250000)⟩, ⟨689, true, (12889/31250)⟩, ⟨369, true, (379367/1000000)⟩, ⟨356, true, (213079/500000)⟩, ⟨235, true, (496813/1000000)⟩, ⟨578, false, (76633/250000)⟩, ⟨58, true, (186531/250000)⟩, ⟨49, true, (229147/500000)⟩, ⟨35, true, (734891/1000000)⟩, ⟨29, true, (287077/1000000)⟩, ⟨25, true, (77027/250000)⟩, ⟨469, true, (264217/1000000)⟩, ⟨367, true, (2821/25000)⟩, ⟨47, true, (164287/1000000)⟩, ⟨147, true, (109817/500000)⟩, ⟨78, true, (44497/250000)⟩, ⟨357, true, (60627/500000)⟩, ⟨347, true, (69193/500000)⟩, ⟨279, true, (108247/500000)⟩, ⟨479, true, (21553/125000)⟩, ⟨249, true, (372567/1000000)⟩, ⟨256, true, (30527/250000)⟩, ⟨359, true, (2051/15625)⟩, ⟨259, true, (65939/500000)⟩, ⟨59, true, (11491/100000)⟩, ⟨358, true, (104267/1000000)⟩, ⟨789, true, (145921/1000000)⟩, ⟨589, true, (120301/1000000)⟩, ⟨38, true, (103077/1000000)⟩, ⟨468, true, (37267/100000)⟩, ⟨45, true, (423817/1000000)⟩, ⟨39, true, (722671/1000000)⟩, ⟨37, true, (110831/500000)⟩, ⟨789, false, (35611/125000)⟩, ⟨237, true, (45313/250000)⟩, ⟨567, true, (3001/15625)⟩, ⟨79, true, (388481/1000000)⟩, ⟨67, true, (26423/250000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 38, 39, 41, 44, 49, 59, 62, 63, 64, 65, 69, 70, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [3, 44, 46, 84, 17, 41], ⟨36, true, (94953/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [4, 45, 47, 85, 16, 25], ⟨68, true, (5761/31250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [5, 46, 48, 86, 63, 33, 7], ⟨369, false, (105913/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [6, 47, 49, 87, 61, 17], ⟨568, false, (148771/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [7, 48, 50, 88, 60, 40, 46], ⟨689, false, (566627/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [61, 15, 12, 3, 44, 74, 73], ⟨456, true, (248671/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [62, 41, 51, 30, 45, 75, 74], ⟨457, true, (5923/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [62, 33, 86, 50, 26, 24, 46], ⟨57, true, (400023/1000000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (400023/1000000)⟩, ⟨457, true, (5923/40000)⟩, ⟨456, true, (248671/1000000)⟩, ⟨689, false, (566627/1000000)⟩, ⟨568, false, (148771/250000)⟩, ⟨369, false, (105913/200000)⟩, ⟨68, true, (5761/31250)⟩, ⟨36, true, (94953/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [63, 34, 87, 51, 94, 7, 93], ⟨67, true, (21331/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [64, 35, 88, 52, 27, 49, 25], ⟨79, true, (197739/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [65, 36, 89, 53, 40, 22, 4], ⟨567, true, (199709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [66, 37, 90, 54, 43, 42, 79], ⟨579, true, (106543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [67, 38, 91, 55, 89, 23, 32], ⟨679, true, (180373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [66, 86, 91, 14, 45, 44, 80], ⟨569, true, (10387/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [65, 20, 91, 92, 93, 37, 42], ⟨467, true, (127063/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, false⟩, [12, 2, 85, 36, 102, 101, 33], ⟨27, true, (67177/500000)⟩⟩]
def state50 : List Endpoint := [⟨27, true, (67177/500000)⟩, ⟨467, true, (127063/1000000)⟩, ⟨569, true, (10387/100000)⟩, ⟨679, true, (180373/1000000)⟩, ⟨579, true, (106543/1000000)⟩, ⟨567, true, (199709/1000000)⟩, ⟨79, true, (197739/500000)⟩, ⟨67, true, (21331/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [13, 3, 86, 37, 91, 54, 25], ⟨478, true, (4907/31250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [13, 82, 19, 6, 34, 16, 54], ⟨37, true, (9121/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [14, 83, 20, 7, 31, 19, 99], ⟨237, true, (93407/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [15, 84, 21, 8, 55, 14], ⟨789, false, (53823/200000)⟩⟩, ⟨.polynomial 43, [11, 41], ⟨39, true, (145269/200000)⟩⟩, ⟨.polynomial 99, [3, 13, 46], ⟨35, true, (374651/500000)⟩⟩, ⟨.polynomial 99, [85, 4, 14], ⟨357, false, (248447/1000000)⟩⟩, ⟨.polynomial 47, [84, 13, 93], ⟨37, false, (87713/250000)⟩⟩]
def state51 : List Endpoint := [⟨37, false, (87713/250000)⟩, ⟨357, false, (248447/1000000)⟩, ⟨35, true, (374651/500000)⟩, ⟨39, true, (145269/200000)⟩, ⟨789, false, (53823/200000)⟩, ⟨237, true, (93407/500000)⟩, ⟨37, true, (9121/40000)⟩, ⟨478, true, (4907/31250)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 47, [85, 6, 94], ⟨79, false, (103661/200000)⟩⟩, ⟨.polynomial 48, [110, 109, 19], ⟨45, true, (434671/1000000)⟩⟩, ⟨.polynomial 49, [48, 50, 9], ⟨48, true, (499299/1000000)⟩⟩, ⟨.polynomial 79, [112, 34, 47], ⟨49, true, (458579/1000000)⟩⟩, ⟨.polynomial 80, [20, 52, 30], ⟨58, true, (757631/1000000)⟩⟩, ⟨.polynomial 50, [112, 20, 95], ⟨17, true, (58531/200000)⟩⟩, ⟨.polynomial 81, [11, 109, 56], ⟨234, true, (2091/5000)⟩⟩, ⟨.polynomial 82, [12, 58, 101], ⟨239, true, (124077/250000)⟩⟩]
def state52 : List Endpoint := [⟨239, true, (124077/250000)⟩, ⟨234, true, (2091/5000)⟩, ⟨17, true, (58531/200000)⟩, ⟨58, true, (757631/1000000)⟩, ⟨49, true, (458579/1000000)⟩, ⟨48, true, (499299/1000000)⟩, ⟨45, true, (434671/1000000)⟩, ⟨79, false, (103661/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨239, true, (124077/250000)⟩, ⟨234, true, (2091/5000)⟩, ⟨17, true, (58531/200000)⟩, ⟨58, true, (757631/1000000)⟩, ⟨49, true, (458579/1000000)⟩, ⟨48, true, (499299/1000000)⟩, ⟨45, true, (434671/1000000)⟩, ⟨79, false, (103661/200000)⟩, ⟨37, false, (87713/250000)⟩, ⟨357, false, (248447/1000000)⟩, ⟨35, true, (374651/500000)⟩, ⟨39, true, (145269/200000)⟩, ⟨789, false, (53823/200000)⟩, ⟨237, true, (93407/500000)⟩, ⟨37, true, (9121/40000)⟩, ⟨478, true, (4907/31250)⟩, ⟨27, true, (67177/500000)⟩, ⟨467, true, (127063/1000000)⟩, ⟨569, true, (10387/100000)⟩, ⟨679, true, (180373/1000000)⟩, ⟨579, true, (106543/1000000)⟩, ⟨567, true, (199709/1000000)⟩, ⟨79, true, (197739/500000)⟩, ⟨67, true, (21331/200000)⟩, ⟨57, true, (400023/1000000)⟩, ⟨457, true, (5923/40000)⟩, ⟨689, false, (566627/1000000)⟩, ⟨369, false, (105913/200000)⟩, ⟨267, true, (3217/25000)⟩, ⟨578, true, (8981/50000)⟩, ⟨57, false, (517553/1000000)⟩, ⟨179, true, (238231/1000000)⟩, ⟨169, true, (127457/1000000)⟩, ⟨123, true, (206319/500000)⟩, ⟨489, true, (40743/250000)⟩, ⟨25, true, (77027/250000)⟩, ⟨78, true, (44497/250000)⟩, ⟨249, true, (372567/1000000)⟩, ⟨359, true, (2051/15625)⟩, ⟨59, true, (11491/100000)⟩, ⟨358, true, (104267/1000000)⟩, ⟨789, true, (145921/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 32, 34, 35, 36, 38, 40, 41, 51, 56, 61, 63, 65, 66, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 52, [73, 28, 61], ⟨127, true, (7867/25000)⟩⟩, ⟨.polynomial 83, [74, 73, 33], ⟨129, true, (313457/1000000)⟩⟩, ⟨.polynomial 54, [69, 67, 33], ⟨139, true, (424231/1000000)⟩⟩, ⟨.polynomial 56, [20, 18, 63], ⟨468, true, (377087/1000000)⟩⟩, ⟨.polynomial 57, [25, 33, 64], ⟨568, true, (472329/1000000)⟩⟩, ⟨.polynomial 84, [65, 24, 46], ⟨689, true, (209647/500000)⟩⟩, ⟨.polynomial 86, [16, 29, 20, 85, 36], ⟨36, true, (195387/1000000)⟩⟩, ⟨.polynomial 60, [0, 46, 18, 86, 65], ⟨69, true, (25671/250000)⟩⟩]
def state53 : List Endpoint := [⟨69, true, (25671/250000)⟩, ⟨36, true, (195387/1000000)⟩, ⟨689, true, (209647/500000)⟩, ⟨568, true, (472329/1000000)⟩, ⟨468, true, (377087/1000000)⟩, ⟨139, true, (424231/1000000)⟩, ⟨129, true, (313457/1000000)⟩, ⟨127, true, (7867/25000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 94, [87, 44, 11, 31, 38], ⟨68, true, (11757/62500)⟩⟩, ⟨.polynomial 5, [91, 49, 19, 85, 58], ⟨38, true, (52711/500000)⟩⟩, ⟨.polynomial 6, [0, 79, 21, 80, 69], ⟨389, true, (28077/250000)⟩⟩, ⟨.polynomial 8, [44, 81, 87, 82, 61], ⟨138, true, (66391/500000)⟩⟩, ⟨.polynomial 95, [22, 76, 18, 52, 65], ⟨345, true, (32803/250000)⟩⟩, ⟨.polynomial 10, [16, 76, 52, 77, 68], ⟨589, true, (15337/125000)⟩⟩, ⟨.polynomial 96, [50, 79, 36, 80, 22], ⟨789, true, (19001/125000)⟩⟩, ⟨.polynomial 15, [5, 79, 18, 85, 69], ⟨358, true, (106593/1000000)⟩⟩]
def state54 : List Endpoint := [⟨358, true, (106593/1000000)⟩, ⟨789, true, (19001/125000)⟩, ⟨589, true, (15337/125000)⟩, ⟨345, true, (32803/250000)⟩, ⟨138, true, (66391/500000)⟩, ⟨389, true, (28077/250000)⟩, ⟨38, true, (52711/500000)⟩, ⟨68, true, (11757/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 17, [27, 78, 93, 54, 61], ⟨59, true, (11559/100000)⟩⟩, ⟨.polynomial 89, [54, 79, 15, 80, 60], ⟨259, true, (2713/20000)⟩⟩, ⟨.polynomial 97, [87, 80, 15, 81, 61], ⟨359, true, (26509/200000)⟩⟩, ⟨.polynomial 90, [20, 2, 88, 54, 19, 25, 77], ⟨249, true, (387787/1000000)⟩⟩, ⟨.polynomial 102, [38, 36, 92, 44, 2, 43, 27], ⟨256, true, (25323/200000)⟩⟩, ⟨.polynomial 67, [8, 37, 27, 34, 31, 95, 80], ⟨257, true, (20243/100000)⟩⟩, ⟨.polynomial 92, [27, 87, 56, 36, 26, 88, 73], ⟨347, true, (144033/1000000)⟩⟩, ⟨.polynomial 25, [26, 88, 9, 37, 6, 89, 74], ⟨357, true, (31143/250000)⟩⟩]
def state55 : List Endpoint := [⟨357, true, (31143/250000)⟩, ⟨347, true, (144033/1000000)⟩, ⟨257, true, (20243/100000)⟩, ⟨256, true, (25323/200000)⟩, ⟨249, true, (387787/1000000)⟩, ⟨359, true, (26509/200000)⟩, ⟨259, true, (2713/20000)⟩, ⟨59, true, (11559/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 26, [47, 13, 84, 35, 15, 89, 51], ⟨78, true, (45803/250000)⟩⟩, ⟨.polynomial 27, [100, 90, 24, 94, 99, 22, 72], ⟨147, true, (110329/500000)⟩⟩, ⟨.polynomial 100, [108, 51, 36, 100, 61, 3, 75], ⟨47, true, (21221/125000)⟩⟩, ⟨.polynomial 29, [37, 87, 11, 50, 17, 48, 80], ⟨367, true, (23299/200000)⟩⟩, ⟨.polynomial 93, [34, 22, 92, 20, 33, 46, 81], ⟨469, true, (278001/1000000)⟩⟩, ⟨.polynomial 103, [35, 14, 93, 51, 34, 49, 82], ⟨479, true, (89019/500000)⟩⟩, ⟨.polynomial 31, [111, 109, 9], ⟨25, true, (62523/200000)⟩⟩, ⟨.polynomial 73, [112, 23, 103], ⟨29, true, (72171/250000)⟩⟩]
def state56 : List Endpoint := [⟨29, true, (72171/250000)⟩, ⟨25, true, (62523/200000)⟩, ⟨479, true, (89019/500000)⟩, ⟨469, true, (278001/1000000)⟩, ⟨367, true, (23299/200000)⟩, ⟨47, true, (21221/125000)⟩, ⟨147, true, (110329/500000)⟩, ⟨78, true, (45803/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨29, true, (72171/250000)⟩, ⟨25, true, (62523/200000)⟩, ⟨479, true, (89019/500000)⟩, ⟨469, true, (278001/1000000)⟩, ⟨367, true, (23299/200000)⟩, ⟨47, true, (21221/125000)⟩, ⟨147, true, (110329/500000)⟩, ⟨78, true, (45803/250000)⟩, ⟨357, true, (31143/250000)⟩, ⟨347, true, (144033/1000000)⟩, ⟨257, true, (20243/100000)⟩, ⟨256, true, (25323/200000)⟩, ⟨249, true, (387787/1000000)⟩, ⟨359, true, (26509/200000)⟩, ⟨259, true, (2713/20000)⟩, ⟨59, true, (11559/100000)⟩, ⟨358, true, (106593/1000000)⟩, ⟨789, true, (19001/125000)⟩, ⟨589, true, (15337/125000)⟩, ⟨345, true, (32803/250000)⟩, ⟨138, true, (66391/500000)⟩, ⟨38, true, (52711/500000)⟩, ⟨69, true, (25671/250000)⟩, ⟨36, true, (195387/1000000)⟩, ⟨568, true, (472329/1000000)⟩, ⟨468, true, (377087/1000000)⟩, ⟨139, true, (424231/1000000)⟩, ⟨17, true, (58531/200000)⟩, ⟨45, true, (434671/1000000)⟩, ⟨357, false, (248447/1000000)⟩, ⟨39, true, (145269/200000)⟩, ⟨789, false, (53823/200000)⟩, ⟨237, true, (93407/500000)⟩, ⟨37, true, (9121/40000)⟩, ⟨679, true, (180373/1000000)⟩, ⟨567, true, (199709/1000000)⟩, ⟨79, true, (197739/500000)⟩, ⟨67, true, (21331/200000)⟩, ⟨57, true, (400023/1000000)⟩, ⟨689, false, (566627/1000000)⟩, ⟨578, true, (8981/50000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨129, false, (141208199/251000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 29, 34, 38, 41, 43, 44, 45, 46, 51, 53, 54, 55, 56, 58, 61, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 98, [33, 38, 8], ⟨35, true, (37631/50000)⟩⟩, ⟨.polynomial 34, [76, 23, 4], ⟨49, true, (94737/200000)⟩⟩, ⟨.polynomial 104, [76, 52, 26], ⟨68, false, (155583/500000)⟩⟩, ⟨.polynomial 74, [53, 10, 43], ⟨57, false, (513663/1000000)⟩⟩, ⟨.polynomial 74, [42, 11, 44], ⟨58, true, (152571/200000)⟩⟩, ⟨.polynomial 74, [43, 55, 12], ⟨578, false, (14663/50000)⟩⟩, ⟨.polynomial 105, [13, 42, 23], ⟨89, true, (365349/500000)⟩⟩, ⟨.polynomial 37, [39, 77, 16], ⟨234, true, (423847/1000000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (423847/1000000)⟩, ⟨89, true, (365349/500000)⟩, ⟨578, false, (14663/50000)⟩, ⟨58, true, (152571/200000)⟩, ⟨57, false, (513663/1000000)⟩, ⟨68, false, (155583/500000)⟩, ⟨49, true, (94737/200000)⟩, ⟨35, true, (37631/50000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 38, [40, 18, 16], ⟨235, true, (64227/125000)⟩⟩, ⟨.polynomial 39, [17, 13, 44], ⟨356, true, (55097/125000)⟩⟩, ⟨.polynomial 41, [14, 72, 44], ⟨369, true, (97467/250000)⟩⟩, ⟨.polynomial 75, [68, 45, 28], ⟨689, true, (425381/1000000)⟩⟩, ⟨.polynomial 76, [39, 8], ⟨15, true, (36427/250000)⟩⟩, ⟨.polynomial 77, [38, 52], ⟨489, true, (168223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [69, 4, 88, 37, 44, 29], ⟨69, true, (20567/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 5, 89, 38, 87, 41, 74], ⟨169, true, (25629/200000)⟩⟩]
def state58 : List Endpoint := [⟨169, true, (25629/200000)⟩, ⟨69, true, (20567/200000)⟩, ⟨489, true, (168223/1000000)⟩, ⟨15, true, (36427/250000)⟩, ⟨689, true, (425381/1000000)⟩, ⟨369, true, (97467/250000)⟩, ⟨356, true, (55097/125000)⟩, ⟨235, true, (64227/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [71, 24, 54, 49, 69, 29], ⟨379, false, (20343/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 25, 55, 50, 89, 43, 76], ⟨179, true, (24417/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [71, 7, 3, 41, 46, 37, 78], ⟨456, true, (256387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [72, 81, 55, 52, 74, 34], ⟨57, false, (127463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [73, 82, 56, 53, 74, 69], ⟨17, false, (65663/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [74, 83, 57, 54, 16, 37, 39], ⟨578, true, (183683/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [74, 3, 96, 97, 99, 14, 13], ⟨236, true, (99349/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [3, 58, 60, 97, 22, 56], ⟨36, true, (24879/125000)⟩⟩]
def state59 : List Endpoint := [⟨36, true, (24879/125000)⟩, ⟨236, true, (99349/500000)⟩, ⟨578, true, (183683/1000000)⟩, ⟨17, false, (65663/125000)⟩, ⟨57, false, (127463/250000)⟩, ⟨456, true, (256387/1000000)⟩, ⟨179, true, (24417/100000)⟩, ⟨379, false, (20343/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [4, 59, 61, 98, 19, 31], ⟨68, true, (192999/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [5, 60, 62, 99, 80, 54], ⟨356, false, (578583/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [6, 61, 63, 100, 79, 39, 9], ⟨369, false, (260017/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [7, 62, 64, 101, 77, 21], ⟨568, false, (586757/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [8, 63, 65, 102, 76, 46, 59], ⟨689, false, (278343/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [79, 53, 4, 103, 44, 22], ⟨69, true, (51491/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [80, 8, 37, 68, 80], ⟨57, false, (637/1250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,8, false⟩, [10, 89, 68, 104, 52, 51, 94], ⟨368, true, (25819/250000)⟩⟩]
def state60 : List Endpoint := [⟨368, true, (25819/250000)⟩, ⟨57, false, (637/1250)⟩, ⟨69, true, (51491/500000)⟩, ⟨689, false, (278343/500000)⟩, ⟨568, false, (586757/1000000)⟩, ⟨369, false, (260017/500000)⟩, ⟨356, false, (578583/1000000)⟩, ⟨68, true, (192999/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [80, 20, 2, 7, 60, 93, 92], ⟨456, true, (12941/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [80, 42, 103, 65, 34, 32, 61], ⟨57, true, (81833/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [81, 43, 104, 66, 110, 10, 109], ⟨67, true, (107941/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,9, true⟩, [82, 44, 105, 67, 35, 65, 33], ⟨79, true, (402721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [83, 45, 106, 68, 47, 26, 3], ⟨567, true, (41661/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [84, 46, 107, 69, 105, 26, 40], ⟨679, true, (187197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [83, 103, 107, 15, 52, 51, 97], ⟨569, true, (52291/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [83, 23, 107, 108, 109, 45, 41], ⟨467, true, (801/6250)⟩⟩]
def state61 : List Endpoint := [⟨467, true, (801/6250)⟩, ⟨569, true, (52291/500000)⟩, ⟨679, true, (187197/1000000)⟩, ⟨567, true, (41661/200000)⟩, ⟨79, true, (402721/1000000)⟩, ⟨67, true, (107941/1000000)⟩, ⟨57, true, (81833/200000)⟩, ⟨456, true, (12941/50000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨467, true, (801/6250)⟩, ⟨569, true, (52291/500000)⟩, ⟨679, true, (187197/1000000)⟩, ⟨567, true, (41661/200000)⟩, ⟨79, true, (402721/1000000)⟩, ⟨67, true, (107941/1000000)⟩, ⟨57, true, (81833/200000)⟩, ⟨456, true, (12941/50000)⟩, ⟨368, true, (25819/250000)⟩, ⟨57, false, (637/1250)⟩, ⟨69, true, (51491/500000)⟩, ⟨689, false, (278343/500000)⟩, ⟨568, false, (586757/1000000)⟩, ⟨369, false, (260017/500000)⟩, ⟨356, false, (578583/1000000)⟩, ⟨36, true, (24879/125000)⟩, ⟨236, true, (99349/500000)⟩, ⟨578, true, (183683/1000000)⟩, ⟨179, true, (24417/100000)⟩, ⟨169, true, (25629/200000)⟩, ⟨489, true, (168223/1000000)⟩, ⟨15, true, (36427/250000)⟩, ⟨235, true, (64227/125000)⟩, ⟨68, false, (155583/500000)⟩, ⟨35, true, (37631/50000)⟩, ⟨25, true, (62523/200000)⟩, ⟨469, true, (278001/1000000)⟩, ⟨367, true, (23299/200000)⟩, ⟨47, true, (21221/125000)⟩, ⟨78, true, (45803/250000)⟩, ⟨357, true, (31143/250000)⟩, ⟨249, true, (387787/1000000)⟩, ⟨59, true, (11559/100000)⟩, ⟨358, true, (106593/1000000)⟩, ⟨789, true, (19001/125000)⟩, ⟨589, true, (15337/125000)⟩, ⟨38, true, (52711/500000)⟩, ⟨468, true, (377087/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 24, 26, 27, 31, 37, 39, 41, 43, 44, 45, 47, 48, 52, 55, 56, 57, 58, 61, 65, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,2, false⟩, [14, 3, 27, 30, 71, 25, 70], ⟨27, true, (68609/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [14, 3, 57, 28, 62, 38, 21], ⟨478, true, (32131/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [14, 53, 19, 5, 26, 17, 38], ⟨37, true, (118653/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [15, 54, 20, 6, 25, 19, 68], ⟨237, true, (192787/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 8,9, true⟩, [16, 55, 21, 7, 39, 15], ⟨789, false, (15711/62500)⟩⟩, ⟨.polynomial 99, [2, 11, 35], ⟨35, true, (771043/1000000)⟩⟩, ⟨.polynomial 99, [55, 12, 36], ⟨37, false, (171379/500000)⟩⟩, ⟨.polynomial 47, [4, 11, 63], ⟨39, true, (733027/1000000)⟩⟩]
def state62 : List Endpoint := [⟨39, true, (733027/1000000)⟩, ⟨37, false, (171379/500000)⟩, ⟨35, true, (771043/1000000)⟩, ⟨789, false, (15711/62500)⟩, ⟨237, true, (192787/1000000)⟩, ⟨37, true, (118653/500000)⟩, ⟨478, true, (32131/200000)⟩, ⟨27, true, (68609/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 47, [56, 5, 64], ⟨79, false, (15907/31250)⟩⟩, ⟨.polynomial 48, [78, 77, 16], ⟨45, true, (22241/50000)⟩⟩, ⟨.polynomial 49, [38, 39, 8], ⟨48, true, (102727/200000)⟩⟩, ⟨.polynomial 79, [80, 21, 37], ⟨49, true, (473983/1000000)⟩⟩, ⟨.polynomial 106, [80, 17, 15], ⟨57, true, (204623/500000)⟩⟩, ⟨.polynomial 80, [0, 42, 30], ⟨58, true, (776141/1000000)⟩⟩, ⟨.polynomial 80, [59, 1, 31], ⟨78, false, (141783/500000)⟩⟩, ⟨.polynomial 50, [82, 20, 67], ⟨17, true, (293941/1000000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (293941/1000000)⟩, ⟨78, false, (141783/500000)⟩, ⟨58, true, (776141/1000000)⟩, ⟨57, true, (204623/500000)⟩, ⟨49, true, (473983/1000000)⟩, ⟨48, true, (102727/200000)⟩, ⟨45, true, (22241/50000)⟩, ⟨79, false, (15907/31250)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 107, [45, 20, 50], ⟨89, true, (737941/1000000)⟩⟩, ⟨.polynomial 83, [80, 79, 36], ⟨129, true, (62829/200000)⟩⟩, ⟨.polynomial 54, [76, 74, 36], ⟨139, true, (43017/100000)⟩⟩, ⟨.polynomial 56, [19, 17, 70], ⟨468, true, (76363/200000)⟩⟩, ⟨.polynomial 57, [23, 37, 71], ⟨568, true, (121247/250000)⟩⟩, ⟨.polynomial 84, [72, 23, 55], ⟨689, true, (86441/200000)⟩⟩, ⟨.polynomial 86, [16, 27, 19, 90, 31], ⟨36, true, (103313/500000)⟩⟩, ⟨.polynomial 60, [0, 55, 15, 91, 72], ⟨69, true, (52513/500000)⟩⟩]
def state64 : List Endpoint := [⟨69, true, (52513/500000)⟩, ⟨36, true, (103313/500000)⟩, ⟨689, true, (86441/200000)⟩, ⟨568, true, (121247/250000)⟩, ⟨468, true, (76363/200000)⟩, ⟨139, true, (43017/100000)⟩, ⟨129, true, (62829/200000)⟩, ⟨89, true, (737941/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 94, [92, 53, 10, 29, 33], ⟨68, true, (197833/1000000)⟩⟩, ⟨.polynomial 5, [96, 58, 19, 90, 67], ⟨38, true, (21679/200000)⟩⟩, ⟨.polynomial 95, [20, 81, 16, 59, 71], ⟨345, true, (135907/1000000)⟩⟩, ⟨.polynomial 108, [17, 80, 48, 81, 67], ⟨59, true, (116767/1000000)⟩⟩, ⟨.polynomial 10, [14, 82, 0, 83, 75], ⟨589, true, (3139/25000)⟩⟩, ⟨.polynomial 109, [98, 8, 97, 9, 52], ⟨456, true, (129533/500000)⟩⟩, ⟨.polynomial 96, [59, 86, 34, 87, 23], ⟨789, true, (7949/50000)⟩⟩, ⟨.polynomial 110, [36, 0, 35, 82, 16], ⟨679, true, (38519/200000)⟩⟩]
def state65 : List Endpoint := [⟨679, true, (38519/200000)⟩, ⟨789, true, (7949/50000)⟩, ⟨456, true, (129533/500000)⟩, ⟨589, true, (3139/25000)⟩, ⟨59, true, (116767/1000000)⟩, ⟨345, true, (135907/1000000)⟩, ⟨38, true, (21679/200000)⟩, ⟨68, true, (197833/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨679, true, (38519/200000)⟩, ⟨789, true, (7949/50000)⟩, ⟨456, true, (129533/500000)⟩, ⟨589, true, (3139/25000)⟩, ⟨59, true, (116767/1000000)⟩, ⟨345, true, (135907/1000000)⟩, ⟨38, true, (21679/200000)⟩, ⟨68, true, (197833/1000000)⟩, ⟨69, true, (52513/500000)⟩, ⟨689, true, (86441/200000)⟩, ⟨568, true, (121247/250000)⟩, ⟨139, true, (43017/100000)⟩, ⟨129, true, (62829/200000)⟩, ⟨89, true, (737941/1000000)⟩, ⟨17, true, (293941/1000000)⟩, ⟨58, true, (776141/1000000)⟩, ⟨57, true, (204623/500000)⟩, ⟨49, true, (473983/1000000)⟩, ⟨48, true, (102727/200000)⟩, ⟨45, true, (22241/50000)⟩, ⟨79, false, (15907/31250)⟩, ⟨39, true, (733027/1000000)⟩, ⟨35, true, (771043/1000000)⟩, ⟨789, false, (15711/62500)⟩, ⟨237, true, (192787/1000000)⟩, ⟨37, true, (118653/500000)⟩, ⟨27, true, (68609/500000)⟩, ⟨569, true, (52291/500000)⟩, ⟨567, true, (41661/200000)⟩, ⟨67, true, (107941/1000000)⟩, ⟨368, true, (25819/250000)⟩, ⟨568, false, (586757/1000000)⟩, ⟨369, false, (260017/500000)⟩, ⟨578, true, (183683/1000000)⟩, ⟨489, true, (168223/1000000)⟩, ⟨249, true, (387787/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (470329/1000000)⟩, ⟨145, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52446298963/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (3397296138403/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 33, 35, 37, 40, 44, 45, 49, 52, 63, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 15, [6, 52, 15, 57, 44], ⟨358, true, (109247/1000000)⟩⟩, ⟨.polynomial 111, [7, 35, 14, 58, 45], ⟨389, true, (115357/1000000)⟩⟩, ⟨.polynomial 89, [37, 52, 14, 53, 39], ⟨259, true, (27759/200000)⟩⟩, ⟨.polynomial 97, [59, 53, 14, 54, 40], ⟨359, true, (133719/1000000)⟩⟩, ⟨.polynomial 102, [31, 30, 62, 20, 1, 33, 24], ⟨256, true, (66197/500000)⟩⟩, ⟨.polynomial 67, [10, 31, 24, 29, 27, 65, 53], ⟨257, true, (211553/1000000)⟩⟩, ⟨.polynomial 92, [24, 59, 40, 31, 23, 60, 48], ⟨347, true, (2349/15625)⟩⟩, ⟨.polynomial 25, [22, 60, 10, 32, 11, 61, 49], ⟨357, true, (4023/31250)⟩⟩]
def state66 : List Endpoint := [⟨357, true, (4023/31250)⟩, ⟨347, true, (2349/15625)⟩, ⟨257, true, (211553/1000000)⟩, ⟨256, true, (66197/500000)⟩, ⟨359, true, (133719/1000000)⟩, ⟨259, true, (27759/200000)⟩, ⟨389, true, (115357/1000000)⟩, ⟨358, true, (109247/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 26, [37, 6, 57, 29, 15, 61, 40], ⟨78, true, (190413/1000000)⟩⟩, ⟨.polynomial 29, [31, 58, 8, 38, 15, 37, 52], ⟨367, true, (4841/40000)⟩⟩, ⟨.polynomial 30, [32, 59, 2, 17, 26, 40, 41], ⟨37, true, (118823/500000)⟩⟩, ⟨.polynomial 93, [30, 20, 63, 19, 29, 38, 54], ⟨469, true, (291773/1000000)⟩⟩, ⟨.polynomial 31, [77, 75, 7], ⟨25, true, (159197/500000)⟩⟩, ⟨.polynomial 98, [2, 29, 5], ⟨35, true, (193907/250000)⟩⟩, ⟨.polynomial 33, [78, 77, 16], ⟨45, true, (222533/500000)⟩⟩, ⟨.polynomial 74, [58, 6, 48], ⟨57, false, (502399/1000000)⟩⟩]
def state67 : List Endpoint := [⟨57, false, (502399/1000000)⟩, ⟨45, true, (222533/500000)⟩, ⟨35, true, (193907/250000)⟩, ⟨25, true, (159197/500000)⟩, ⟨469, true, (291773/1000000)⟩, ⟨37, true, (118823/500000)⟩, ⟨367, true, (4841/40000)⟩, ⟨78, true, (190413/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 74, [32, 7, 49], ⟨58, true, (391671/500000)⟩⟩, ⟨.polynomial 74, [33, 60, 8], ⟨578, false, (69209/250000)⟩⟩, ⟨.polynomial 112, [47, 26, 18], ⟨79, true, (202781/500000)⟩⟩, ⟨.polynomial 105, [10, 0, 20], ⟨89, true, (150991/200000)⟩⟩, ⟨.polynomial 38, [44, 14, 12], ⟨235, true, (133269/250000)⟩⟩, ⟨.polynomial 39, [13, 11, 49], ⟨356, true, (229033/500000)⟩⟩, ⟨.polynomial 41, [12, 75, 22], ⟨369, true, (20331/50000)⟩⟩, ⟨.polynomial 75, [72, 23, 24], ⟨689, true, (17783/40000)⟩⟩]
def state68 : List Endpoint := [⟨689, true, (17783/40000)⟩, ⟨369, true, (20331/50000)⟩, ⟨356, true, (229033/500000)⟩, ⟨235, true, (133269/250000)⟩, ⟨89, true, (150991/200000)⟩, ⟨79, true, (202781/500000)⟩, ⟨578, false, (69209/250000)⟩, ⟨58, true, (391671/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨689, true, (17783/40000)⟩, ⟨369, true, (20331/50000)⟩, ⟨356, true, (229033/500000)⟩, ⟨235, true, (133269/250000)⟩, ⟨89, true, (150991/200000)⟩, ⟨79, true, (202781/500000)⟩, ⟨578, false, (69209/250000)⟩, ⟨58, true, (391671/500000)⟩, ⟨57, false, (502399/1000000)⟩, ⟨45, true, (222533/500000)⟩, ⟨35, true, (193907/250000)⟩, ⟨25, true, (159197/500000)⟩, ⟨469, true, (291773/1000000)⟩, ⟨37, true, (118823/500000)⟩, ⟨78, true, (190413/1000000)⟩, ⟨357, true, (4023/31250)⟩, ⟨347, true, (2349/15625)⟩, ⟨256, true, (66197/500000)⟩, ⟨359, true, (133719/1000000)⟩, ⟨259, true, (27759/200000)⟩, ⟨358, true, (109247/1000000)⟩, ⟨789, true, (7949/50000)⟩, ⟨589, true, (3139/25000)⟩, ⟨59, true, (116767/1000000)⟩, ⟨38, true, (21679/200000)⟩, ⟨568, true, (121247/250000)⟩, ⟨17, true, (293941/1000000)⟩, ⟨789, false, (15711/62500)⟩, ⟨237, true, (192787/1000000)⟩, ⟨27, true, (68609/500000)⟩, ⟨567, true, (41661/200000)⟩, ⟨67, true, (107941/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 25, 27, 28, 30, 34, 38, 47, 48, 50, 52, 53, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 76, [26, 8], ⟨15, true, (29917/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [42, 48, 6, 14, 43, 24], ⟨57, false, (498147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [43, 49, 7, 15, 9, 22, 24], ⟨578, true, (188557/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,2, false⟩, [1, 33, 34, 59, 14, 32], ⟨26, true, (5913/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [2, 34, 35, 60, 14, 17], ⟨36, true, (212433/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [3, 35, 36, 61, 12, 19], ⟨68, true, (205287/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [4, 36, 37, 62, 64, 9, 34], ⟨236, true, (206987/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [5, 37, 38, 63, 45, 13], ⟨568, false, (28731/50000)⟩⟩]
def state69 : List Endpoint := [⟨568, false, (28731/50000)⟩, ⟨236, true, (206987/1000000)⟩, ⟨68, true, (205287/1000000)⟩, ⟨36, true, (212433/1000000)⟩, ⟨26, true, (5913/62500)⟩, ⟨578, true, (188557/1000000)⟩, ⟨57, false, (498147/1000000)⟩, ⟨15, true, (29917/200000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [6, 38, 39, 64, 45, 30, 35], ⟨689, false, (27133/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [47, 34, 3, 65, 32, 13], ⟨69, true, (26863/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [47, 10, 0, 4, 19, 56, 55], ⟨456, true, (135787/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [47, 27, 64, 39, 22, 21, 20], ⟨57, true, (16793/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [48, 28, 65, 40, 8, 7, 69], ⟨67, true, (22039/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [49, 29, 66, 41, 30, 15, 2], ⟨567, true, (10947/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 6,9, true⟩, [50, 30, 67, 42, 65, 15, 26], ⟨679, true, (39051/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [49, 64, 67, 8, 34, 33, 59], ⟨569, true, (10519/100000)⟩⟩]
def state70 : List Endpoint := [⟨569, true, (10519/100000)⟩, ⟨679, true, (39051/200000)⟩, ⟨567, true, (10947/50000)⟩, ⟨67, true, (22039/200000)⟩, ⟨57, true, (16793/40000)⟩, ⟨456, true, (135787/500000)⟩, ⟨69, true, (26863/250000)⟩, ⟨689, false, (27133/50000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨569, true, (10519/100000)⟩, ⟨679, true, (39051/200000)⟩, ⟨567, true, (10947/50000)⟩, ⟨67, true, (22039/200000)⟩, ⟨57, true, (16793/40000)⟩, ⟨456, true, (135787/500000)⟩, ⟨69, true, (26863/250000)⟩, ⟨689, false, (27133/50000)⟩, ⟨568, false, (28731/50000)⟩, ⟨68, true, (205287/1000000)⟩, ⟨36, true, (212433/1000000)⟩, ⟨578, true, (188557/1000000)⟩, ⟨15, true, (29917/200000)⟩, ⟨58, true, (391671/500000)⟩, ⟨35, true, (193907/250000)⟩, ⟨357, true, (4023/31250)⟩, ⟨358, true, (109247/1000000)⟩, ⟨789, true, (7949/50000)⟩, ⟨38, true, (21679/200000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (470329/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 23, 26, 31, 36, 37, 40, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 70, 71, 72, 73, 74] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [8, 28, 11, 2, 14, 10, 18], ⟨37, true, (250523/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [9, 29, 12, 3, 14, 10], ⟨78, true, (6067/31250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 5,6, true⟩, [9, 19, 3, 30, 10, 2], ⟨567, false, (289773/1000000)⟩⟩, ⟨.polynomial 99, [2, 7, 18], ⟨35, true, (199771/250000)⟩⟩, ⟨.polynomial 99, [31, 8, 19], ⟨37, false, (163967/500000)⟩⟩, ⟨.polynomial 48, [43, 42, 10], ⟨45, true, (228787/500000)⟩⟩, ⟨.polynomial 106, [43, 9, 8], ⟨57, true, (84427/200000)⟩⟩, ⟨.polynomial 80, [0, 5, 18], ⟨58, true, (201209/250000)⟩⟩]
def state71 : List Endpoint := [⟨58, true, (201209/250000)⟩, ⟨57, true, (84427/200000)⟩, ⟨45, true, (228787/500000)⟩, ⟨37, false, (163967/500000)⟩, ⟨35, true, (199771/250000)⟩, ⟨567, false, (289773/1000000)⟩, ⟨78, true, (6067/31250)⟩, ⟨37, true, (250523/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 80, [31, 6, 19], ⟨57, false, (246897/500000)⟩⟩, ⟨.polynomial 80, [32, 2, 20], ⟨78, false, (265803/1000000)⟩⟩, ⟨.polynomial 113, [13, 16, 11], ⟨79, true, (206451/500000)⟩⟩, ⟨.polynomial 107, [9, 0, 28], ⟨89, true, (383013/500000)⟩⟩, ⟨.polynomial 57, [14, 23, 40], ⟨568, true, (500497/1000000)⟩⟩, ⟨.polynomial 84, [41, 14, 30], ⟨689, true, (89447/200000)⟩⟩, ⟨.polynomial 86, [10, 17, 13, 51, 5], ⟨36, true, (112753/500000)⟩⟩, ⟨.polynomial 5, [54, 31, 11, 50, 36], ⟨38, true, (56093/500000)⟩⟩]
def state72 : List Endpoint := [⟨38, true, (56093/500000)⟩, ⟨36, true, (112753/500000)⟩, ⟨689, true, (89447/200000)⟩, ⟨568, true, (500497/1000000)⟩, ⟨89, true, (383013/500000)⟩, ⟨79, true, (206451/500000)⟩, ⟨78, false, (265803/1000000)⟩, ⟨57, false, (246897/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 108, [10, 45, 28, 46, 36], ⟨59, true, (24011/200000)⟩⟩, ⟨.polynomial 10, [9, 47, 0, 48, 42], ⟨589, true, (130057/1000000)⟩⟩, ⟨.polynomial 114, [55, 46, 21, 5, 15], ⟨68, true, (13761/62500)⟩⟩, ⟨.polynomial 115, [56, 5, 0, 19, 27], ⟨69, true, (7043/62500)⟩⟩, ⟨.polynomial 116, [13, 53, 18, 35, 15], ⟨578, true, (195929/1000000)⟩⟩, ⟨.polynomial 96, [19, 53, 10, 54, 16], ⟨789, true, (86077/500000)⟩⟩, ⟨.polynomial 117, [15, 50, 25, 1, 19], ⟨78, true, (52497/250000)⟩⟩, ⟨.polynomial 117, [16, 51, 26, 2, 13], ⟨567, true, (57231/250000)⟩⟩]
def state73 : List Endpoint := [⟨567, true, (57231/250000)⟩, ⟨78, true, (52497/250000)⟩, ⟨789, true, (86077/500000)⟩, ⟨578, true, (195929/1000000)⟩, ⟨69, true, (7043/62500)⟩, ⟨68, true, (13761/62500)⟩, ⟨589, true, (130057/1000000)⟩, ⟨59, true, (24011/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨567, true, (57231/250000)⟩, ⟨78, true, (52497/250000)⟩, ⟨789, true, (86077/500000)⟩, ⟨578, true, (195929/1000000)⟩, ⟨69, true, (7043/62500)⟩, ⟨68, true, (13761/62500)⟩, ⟨589, true, (130057/1000000)⟩, ⟨38, true, (56093/500000)⟩, ⟨36, true, (112753/500000)⟩, ⟨89, true, (383013/500000)⟩, ⟨79, true, (206451/500000)⟩, ⟨78, false, (265803/1000000)⟩, ⟨58, true, (201209/250000)⟩, ⟨57, true, (84427/200000)⟩, ⟨35, true, (199771/250000)⟩, ⟨67, true, (22039/200000)⟩, ⟨568, false, (28731/50000)⟩, ⟨189, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 16, 17, 20, 27, 32, 43, 46, 47, 48, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 110, [15, 2, 10, 23, 11], ⟨679, true, (107919/500000)⟩⟩, ⟨.polynomial 15, [8, 26, 13, 29, 21], ⟨358, true, (113259/1000000)⟩⟩, ⟨.polynomial 118, [9, 25, 7, 29, 13], ⟨368, true, (116287/1000000)⟩⟩, ⟨.polynomial 119, [32, 9, 12, 27, 20], ⟨59, true, (15097/125000)⟩⟩, ⟨.polynomial 120, [4, 11, 27, 18, 7, 12, 20], ⟨37, true, (250913/1000000)⟩⟩, ⟨.polynomial 25, [17, 31, 11, 0, 1, 32, 23], ⟨357, true, (67721/500000)⟩⟩, ⟨.polynomial 30, [20, 29, 0, 11, 19, 3, 22], ⟨37, true, (266653/1000000)⟩⟩, ⟨.polynomial 36, [37, 22, 7], ⟨57, true, (432119/1000000)⟩⟩]
def state74 : List Endpoint := [⟨57, true, (432119/1000000)⟩, ⟨37, true, (266653/1000000)⟩, ⟨357, true, (67721/500000)⟩, ⟨37, true, (250913/1000000)⟩, ⟨59, true, (15097/125000)⟩, ⟨368, true, (116287/1000000)⟩, ⟨358, true, (113259/1000000)⟩, ⟨679, true, (107919/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 74, [0, 27, 11], ⟨78, false, (248447/1000000)⟩⟩, ⟨.polynomial 74, [1, 10, 12], ⟨58, true, (209509/250000)⟩⟩, ⟨.polynomial 112, [25, 14, 9], ⟨79, true, (438721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [32, 37, 0, 4, 33, 7], ⟨57, false, (231273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [33, 38, 1, 5, 2, 10, 18], ⟨578, true, (99451/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 7,8, false⟩, [1, 13, 28, 43, 4, 0], ⟨678, false, (1149/12500)⟩⟩]
def state75 : List Endpoint := [⟨678, false, (1149/12500)⟩, ⟨578, true, (99451/500000)⟩, ⟨57, false, (231273/500000)⟩, ⟨79, true, (438721/1000000)⟩, ⟨58, true, (209509/250000)⟩, ⟨78, false, (248447/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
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
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 37) (u := 0) (low := (93/1000)) (high := (1149/12500))
    hstate75 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpmpmmpm
