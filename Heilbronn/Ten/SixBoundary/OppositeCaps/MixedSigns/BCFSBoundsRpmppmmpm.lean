module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppm

/-! The scalar contradiction of the BC/FS route BoundsRpmppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmpm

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9113451885173/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2710875915969/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((194574505837/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-27071539/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((666530676173/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-299699705659/43140625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((145410001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13193363926231/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-404041542139/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (351/1000) (66/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 53, 45], ⟨356, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [4, 50, 44], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [4, 51, 41], ⟨469, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [76, 45, 74, 50, 6], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [54, 49, 53, 50, 8], ⟨126, true, (139181/1000000)⟩⟩, ⟨.polynomial 5, [54, 49, 52, 50, 9], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [74, 40, 72, 42, 18], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 7, [43, 38, 42, 41, 6], ⟨138, true, (102133/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (102133/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (139181/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨469, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩, ⟨356, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 32, 55, 33, 11], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [80, 33, 65, 59, 20], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [57, 31, 0, 37, 10], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 11, [62, 65, 38, 80, 58, 71, 11], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 12, [50, 67, 38, 76, 46, 74, 20], ⟨346, true, (122941/1000000)⟩⟩, ⟨.polynomial 13, [64, 69, 43, 9, 63, 71, 14], ⟨49, true, (139531/500000)⟩⟩, ⟨.polynomial 14, [81, 59, 48, 86, 80, 60, 20], ⟨16, true, (97733/1000000)⟩⟩, ⟨.polynomial 15, [87, 49, 60, 82, 85, 51, 20], ⟨56, true, (69211/500000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (69211/500000)⟩, ⟨16, true, (97733/1000000)⟩, ⟨49, true, (139531/500000)⟩, ⟨346, true, (122941/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 8, 71, 54, 78, 50, 28], ⟨468, true, (115343/1000000)⟩⟩, ⟨.polynomial 17, [1, 9, 72, 53, 76, 51, 29], ⟨568, true, (135371/1000000)⟩⟩, ⟨.polynomial 18, [69, 52, 63, 56, 67, 54, 23], ⟨456, true, (175587/1000000)⟩⟩, ⟨.polynomial 19, [68, 52, 60, 57, 67, 53, 24], ⟨467, true, (14257/125000)⟩⟩, ⟨.polynomial 20, [88, 45, 80, 58, 85, 50, 31], ⟨357, true, (33041/200000)⟩⟩, ⟨.polynomial 21, [62, 10, 36, 71, 15, 46, 19], ⟨279, true, (15537/125000)⟩⟩, ⟨.polynomial 22, [95, 42, 8, 67, 18, 3, 24], ⟨56, true, (1391/10000)⟩⟩, ⟨.polynomial 23, [96, 46, 73, 83, 94, 52, 34], ⟨257, true, (131659/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (131659/1000000)⟩, ⟨56, true, (1391/10000)⟩, ⟨279, true, (15537/125000)⟩, ⟨357, true, (33041/200000)⟩, ⟨467, true, (14257/125000)⟩, ⟨456, true, (175587/1000000)⟩, ⟨568, true, (135371/1000000)⟩, ⟨468, true, (115343/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 39, 13, 65, 14, 4, 26], ⟨167, true, (96653/1000000)⟩⟩, ⟨.polynomial 25, [75, 40, 50, 19, 73, 42, 22], ⟨127, true, (18589/125000)⟩⟩, ⟨.polynomial 26, [14, 83, 51], ⟨14, true, (317659/1000000)⟩⟩, ⟨.polynomial 27, [90, 82, 10], ⟨48, true, (301343/1000000)⟩⟩, ⟨.polynomial 28, [81, 23, 62], ⟨123, true, (325181/1000000)⟩⟩, ⟨.polynomial 29, [78, 74, 10], ⟨245, true, (361587/1000000)⟩⟩, ⟨.polynomial 30, [6, 4, 53], ⟨125, true, (373371/1000000)⟩⟩, ⟨.polynomial 31, [76, 71, 13], ⟨258, true, (321371/1000000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (321371/1000000)⟩, ⟨125, true, (373371/1000000)⟩, ⟨245, true, (361587/1000000)⟩, ⟨123, true, (325181/1000000)⟩, ⟨48, true, (301343/1000000)⟩, ⟨14, true, (317659/1000000)⟩, ⟨127, true, (18589/125000)⟩, ⟨167, true, (96653/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [8, 10, 51], ⟨259, true, (69791/200000)⟩⟩, ⟨.polynomial 33, [58, 13, 8], ⟨146, true, (303709/1000000)⟩⟩, ⟨.polynomial 34, [14, 25, 49], ⟨469, true, (62059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [49, 22, 98, 101, 95, 14, 64], ⟨567, true, (50563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 29, 13, 102, 8, 73, 64], ⟨468, true, (64241/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [48, 62, 94, 25, 95, 64, 58], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [48, 61, 95, 98, 111, 8, 88], ⟨247, true, (69823/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 62, 96, 99, 109, 84, 34], ⟨267, true, (99507/1000000)⟩⟩]
def state4 : List Endpoint := [⟨267, true, (99507/1000000)⟩, ⟨247, true, (69823/200000)⟩, ⟨579, true, (28993/250000)⟩, ⟨468, true, (64241/500000)⟩, ⟨567, true, (50563/500000)⟩, ⟨469, true, (62059/200000)⟩, ⟨146, true, (303709/1000000)⟩, ⟨259, true, (69791/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨267, true, (99507/1000000)⟩, ⟨247, true, (69823/200000)⟩, ⟨579, true, (28993/250000)⟩, ⟨468, true, (64241/500000)⟩, ⟨567, true, (50563/500000)⟩, ⟨469, true, (62059/200000)⟩, ⟨146, true, (303709/1000000)⟩, ⟨259, true, (69791/200000)⟩, ⟨258, true, (321371/1000000)⟩, ⟨125, true, (373371/1000000)⟩, ⟨245, true, (361587/1000000)⟩, ⟨123, true, (325181/1000000)⟩, ⟨48, true, (301343/1000000)⟩, ⟨14, true, (317659/1000000)⟩, ⟨127, true, (18589/125000)⟩, ⟨167, true, (96653/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (1391/10000)⟩, ⟨456, true, (175587/1000000)⟩, ⟨16, true, (97733/1000000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (102133/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨126, true, (139181/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 25, 28, 29, 30, 32, 33, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 65, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 85, 87, 89, 90, 92, 94, 95, 96, 100, 101, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [36, 2, 66, 69, 71, 18, 5], ⟨467, true, (16907/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [36, 45, 68, 20, 82, 12, 66], ⟨236, true, (30419/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [35, 26, 63, 0, 78, 75, 71], ⟨67, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [35, 58, 28, 1, 11, 59, 50], ⟨568, true, (38351/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [35, 22, 65, 67, 82, 17, 74], ⟨16, true, (148349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [36, 23, 66, 68, 69, 14], ⟨126, true, (143863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [37, 24, 67, 69, 68, 13], ⟨269, true, (35143/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [38, 25, 68, 70, 37, 60], ⟨146, false, (77947/125000)⟩⟩]
def state5 : List Endpoint := [⟨146, false, (77947/125000)⟩, ⟨269, true, (35143/250000)⟩, ⟨126, true, (143863/1000000)⟩, ⟨16, true, (148349/1000000)⟩, ⟨568, true, (38351/250000)⟩, ⟨67, true, (28993/250000)⟩, ⟨236, true, (30419/250000)⟩, ⟨467, true, (16907/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [39, 26, 69, 71, 37, 58], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [39, 15, 3, 72, 74, 67, 32], ⟨368, true, (93969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [40, 59, 24, 11, 72, 31], ⟨479, true, (56279/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 26, 10, 60, 61, 57, 56], ⟨579, true, (6037/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [3, 54, 1, 11, 92, 89, 38], ⟨27, true, (30691/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 55, 2, 12, 26, 8, 81], ⟨17, true, (136211/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 56, 3, 13, 78, 8, 36], ⟨127, true, (193991/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [6, 57, 4, 14, 77, 8], ⟨279, true, (4001/31250)⟩⟩]
def state6 : List Endpoint := [⟨279, true, (4001/31250)⟩, ⟨127, true, (193991/1000000)⟩, ⟨17, true, (136211/1000000)⟩, ⟨27, true, (30691/250000)⟩, ⟨579, true, (6037/50000)⟩, ⟨479, true, (56279/500000)⟩, ⟨368, true, (93969/1000000)⟩, ⟨469, false, (627687/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [28, 51], ⟨148, true, (69603/500000)⟩⟩, ⟨.polynomial 36, [91, 12, 72], ⟨13, true, (334349/1000000)⟩⟩, ⟨.polynomial 37, [92, 15, 72], ⟨37, true, (75493/250000)⟩⟩, ⟨.polynomial 38, [39, 5, 68], ⟨14, true, (36087/100000)⟩⟩, ⟨.polynomial 39, [91, 87, 23], ⟨48, true, (157241/500000)⟩⟩, ⟨.polynomial 40, [41, 87, 10], ⟨49, true, (337217/1000000)⟩⟩, ⟨.polynomial 41, [39, 89, 18], ⟨58, true, (12047/31250)⟩⟩, ⟨.polynomial 0, [21, 84, 47], ⟨235, true, (363949/1000000)⟩⟩]
def state7 : List Endpoint := [⟨235, true, (363949/1000000)⟩, ⟨58, true, (12047/31250)⟩, ⟨49, true, (337217/1000000)⟩, ⟨48, true, (157241/500000)⟩, ⟨14, true, (36087/100000)⟩, ⟨37, true, (75493/250000)⟩, ⟨13, true, (334349/1000000)⟩, ⟨148, true, (69603/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [22, 18, 79], ⟨123, true, (358539/1000000)⟩⟩, ⟨.polynomial 43, [41, 10, 73], ⟨125, true, (8373/20000)⟩⟩, ⟨.polynomial 44, [87, 86, 22], ⟨258, true, (84851/250000)⟩⟩, ⟨.polynomial 45, [43, 11, 15], ⟨259, true, (380431/1000000)⟩⟩, ⟨.polynomial 46, [77, 27, 43], ⟨146, true, (324909/1000000)⟩⟩, ⟨.polynomial 47, [33, 17, 71], ⟨569, true, (157433/500000)⟩⟩, ⟨.polynomial 3, [110, 52, 108, 92, 60], ⟨29, true, (1634/15625)⟩⟩, ⟨.polynomial 4, [95, 92, 94, 5, 62], ⟨126, true, (29993/200000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (29993/200000)⟩, ⟨29, true, (1634/15625)⟩, ⟨569, true, (157433/500000)⟩, ⟨146, true, (324909/1000000)⟩, ⟨259, true, (380431/1000000)⟩, ⟨258, true, (84851/250000)⟩, ⟨125, true, (8373/20000)⟩, ⟨123, true, (358539/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨126, true, (29993/200000)⟩, ⟨29, true, (1634/15625)⟩, ⟨569, true, (157433/500000)⟩, ⟨146, true, (324909/1000000)⟩, ⟨259, true, (380431/1000000)⟩, ⟨258, true, (84851/250000)⟩, ⟨125, true, (8373/20000)⟩, ⟨123, true, (358539/1000000)⟩, ⟨235, true, (363949/1000000)⟩, ⟨58, true, (12047/31250)⟩, ⟨49, true, (337217/1000000)⟩, ⟨48, true, (157241/500000)⟩, ⟨14, true, (36087/100000)⟩, ⟨37, true, (75493/250000)⟩, ⟨13, true, (334349/1000000)⟩, ⟨148, true, (69603/500000)⟩, ⟨127, true, (193991/1000000)⟩, ⟨17, true, (136211/1000000)⟩, ⟨27, true, (30691/250000)⟩, ⟨479, true, (56279/500000)⟩, ⟨368, true, (93969/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨16, true, (148349/1000000)⟩, ⟨236, true, (30419/250000)⟩, ⟨467, true, (16907/125000)⟩, ⟨267, true, (99507/1000000)⟩, ⟨245, true, (361587/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 27, 30, 31, 32, 42, 48, 53, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 106, 107, 109, 110, 111, 112, 113] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 5, [63, 4, 62, 61, 35], ⟨269, true, (72407/500000)⟩⟩, ⟨.polynomial 48, [8, 59, 66, 60, 39], ⟨138, true, (112159/1000000)⟩⟩, ⟨.polynomial 9, [76, 31, 69, 66, 43], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 10, [65, 50, 0, 53, 34], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 49, [31, 21, 57, 22, 68, 72, 36], ⟨47, true, (154899/1000000)⟩⟩, ⟨.polynomial 12, [64, 71, 8, 75, 60, 16, 44], ⟨346, true, (66497/500000)⟩⟩, ⟨.polynomial 50, [61, 11, 26, 12, 4, 67, 43], ⟨168, true, (6751/62500)⟩⟩, ⟨.polynomial 15, [82, 62, 68, 21, 80, 64, 43], ⟨56, true, (73111/500000)⟩⟩]
def state9 : List Endpoint := [⟨56, true, (73111/500000)⟩, ⟨168, true, (6751/62500)⟩, ⟨346, true, (66497/500000)⟩, ⟨47, true, (154899/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨138, true, (112159/1000000)⟩, ⟨269, true, (72407/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [0, 6, 74, 65, 17, 63, 50], ⟨568, true, (153807/1000000)⟩⟩, ⟨.polynomial 18, [36, 64, 70, 68, 72, 66, 45], ⟨456, true, (7489/40000)⟩⟩, ⟨.polynomial 20, [82, 59, 78, 69, 23, 63, 51], ⟨357, true, (42243/250000)⟩⟩, ⟨.polynomial 21, [37, 7, 56, 75, 10, 60, 33], ⟨279, true, (28141/200000)⟩⟩, ⟨.polynomial 22, [88, 14, 22, 73, 13, 2, 45], ⟨56, true, (19793/125000)⟩⟩, ⟨.polynomial 51, [40, 59, 63, 29, 17, 62, 46], ⟨157, true, (49657/500000)⟩⟩, ⟨.polynomial 24, [78, 59, 10, 40, 11, 39, 47], ⟨167, true, (99827/1000000)⟩⟩, ⟨.polynomial 52, [91, 61, 27, 3, 89, 34, 49], ⟨79, true, (99477/1000000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (99477/1000000)⟩, ⟨167, true, (99827/1000000)⟩, ⟨157, true, (49657/500000)⟩, ⟨56, true, (19793/125000)⟩, ⟨279, true, (28141/200000)⟩, ⟨357, true, (42243/250000)⟩, ⟨456, true, (7489/40000)⟩, ⟨568, true, (153807/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 26, [11, 33, 65], ⟨14, true, (38411/100000)⟩⟩, ⟨.polynomial 53, [85, 34, 3], ⟨15, true, (13141/40000)⟩⟩, ⟨.polynomial 54, [5, 84, 9], ⟨58, true, (405151/1000000)⟩⟩, ⟨.polynomial 28, [43, 19, 74], ⟨123, true, (364641/1000000)⟩⟩, ⟨.polynomial 29, [83, 81, 10], ⟨245, true, (14929/40000)⟩⟩, ⟨.polynomial 30, [49, 37, 7], ⟨125, true, (106241/250000)⟩⟩, ⟨.polynomial 33, [71, 47, 7], ⟨146, true, (328083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 17, 92, 94, 91, 12, 75], ⟨567, true, (2031/20000)⟩⟩]
def state11 : List Endpoint := [⟨567, true, (2031/20000)⟩, ⟨146, true, (328083/1000000)⟩, ⟨125, true, (106241/250000)⟩, ⟨245, true, (14929/40000)⟩, ⟨123, true, (364641/1000000)⟩, ⟨58, true, (405151/1000000)⟩, ⟨15, true, (13141/40000)⟩, ⟨14, true, (38411/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 79, 47, 95, 35, 82, 39], ⟨468, true, (817/6250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 80, 48, 96, 6, 81, 73], ⟨568, true, (158557/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 12, 43, 94, 102, 5, 90], ⟨247, true, (89231/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 13, 44, 95, 100, 88, 27], ⟨267, true, (101027/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 14, 45, 96, 97, 18, 5], ⟨467, true, (36393/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 22, 95, 52, 106, 9, 94], ⟨236, true, (126549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [67, 60, 91, 0, 48, 43, 98], ⟨67, true, (12471/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [67, 86, 31, 1, 39, 88], ⟨356, true, (30569/200000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (30569/200000)⟩, ⟨67, true, (12471/100000)⟩, ⟨236, true, (126549/1000000)⟩, ⟨467, true, (36393/250000)⟩, ⟨267, true, (101027/1000000)⟩, ⟨247, true, (89231/250000)⟩, ⟨568, true, (158557/1000000)⟩, ⟨468, true, (817/6250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨356, true, (30569/200000)⟩, ⟨67, true, (12471/100000)⟩, ⟨236, true, (126549/1000000)⟩, ⟨467, true, (36393/250000)⟩, ⟨267, true, (101027/1000000)⟩, ⟨247, true, (89231/250000)⟩, ⟨568, true, (158557/1000000)⟩, ⟨468, true, (817/6250)⟩, ⟨567, true, (2031/20000)⟩, ⟨146, true, (328083/1000000)⟩, ⟨125, true, (106241/250000)⟩, ⟨245, true, (14929/40000)⟩, ⟨15, true, (13141/40000)⟩, ⟨14, true, (38411/100000)⟩, ⟨79, true, (99477/1000000)⟩, ⟨167, true, (99827/1000000)⟩, ⟨157, true, (49657/500000)⟩, ⟨56, true, (19793/125000)⟩, ⟨279, true, (28141/200000)⟩, ⟨456, true, (7489/40000)⟩, ⟨47, true, (154899/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨138, true, (112159/1000000)⟩, ⟨29, true, (1634/15625)⟩, ⟨569, true, (157433/500000)⟩, ⟨127, true, (193991/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 22, 27, 28, 29, 30, 33, 34, 48, 53, 54, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [34, 19, 60, 62, 73, 13, 12], ⟨16, true, (163981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [35, 20, 61, 63, 64, 11], ⟨126, true, (4713/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [35, 11, 0, 64, 66, 59, 25], ⟨368, true, (11879/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [36, 51, 29, 8, 64, 24], ⟨479, true, (56729/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 19, 7, 52, 53, 50, 29], ⟨579, true, (126089/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [32, 49, 1, 8, 79, 77, 29], ⟨27, true, (123243/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [33, 50, 2, 9, 19, 5, 72], ⟨17, true, (148961/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [34, 51, 3, 10, 70, 5, 29], ⟨127, true, (97853/500000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (97853/500000)⟩, ⟨17, true, (148961/1000000)⟩, ⟨27, true, (123243/1000000)⟩, ⟨579, true, (126089/1000000)⟩, ⟨479, true, (56729/500000)⟩, ⟨368, true, (11879/125000)⟩, ⟨126, true, (4713/31250)⟩, ⟨16, true, (163981/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [78, 9, 61], ⟨37, true, (31071/100000)⟩⟩, ⟨.polynomial 38, [29, 2, 57], ⟨14, true, (19843/50000)⟩⟩, ⟨.polynomial 39, [78, 75, 17], ⟨48, true, (3959/12500)⟩⟩, ⟨.polynomial 40, [31, 25, 7], ⟨49, true, (183917/500000)⟩⟩, ⟨.polynomial 41, [29, 77, 18], ⟨58, true, (409901/1000000)⟩⟩, ⟨.polynomial 0, [15, 73, 13], ⟨235, true, (186197/500000)⟩⟩, ⟨.polynomial 42, [16, 12, 68], ⟨123, true, (74073/200000)⟩⟩, ⟨.polynomial 43, [44, 7, 31], ⟨125, true, (426679/1000000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (426679/1000000)⟩, ⟨123, true, (74073/200000)⟩, ⟨235, true, (186197/500000)⟩, ⟨58, true, (409901/1000000)⟩, ⟨49, true, (183917/500000)⟩, ⟨48, true, (3959/12500)⟩, ⟨14, true, (19843/50000)⟩, ⟨37, true, (31071/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [76, 75, 22], ⟨258, true, (344557/1000000)⟩⟩, ⟨.polynomial 45, [46, 35, 12], ⟨259, true, (398453/1000000)⟩⟩, ⟨.polynomial 46, [66, 21, 33], ⟨146, true, (338399/1000000)⟩⟩, ⟨.polynomial 47, [27, 14, 63], ⟨569, true, (320639/1000000)⟩⟩, ⟨.polynomial 3, [94, 42, 93, 81, 53], ⟨29, true, (52381/500000)⟩⟩, ⟨.polynomial 4, [84, 81, 83, 5, 55], ⟨126, true, (18881/125000)⟩⟩, ⟨.polynomial 5, [84, 4, 83, 82, 56], ⟨269, true, (147243/1000000)⟩⟩, ⟨.polynomial 48, [8, 80, 87, 81, 60], ⟨138, true, (4553/40000)⟩⟩]
def state15 : List Endpoint := [⟨138, true, (4553/40000)⟩, ⟨269, true, (147243/1000000)⟩, ⟨126, true, (18881/125000)⟩, ⟨29, true, (52381/500000)⟩, ⟨569, true, (320639/1000000)⟩, ⟨146, true, (338399/1000000)⟩, ⟨259, true, (398453/1000000)⟩, ⟨258, true, (344557/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 55, [10, 78, 26, 80, 59], ⟨356, true, (30807/200000)⟩⟩, ⟨.polynomial 9, [98, 46, 91, 88, 65], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 10, [87, 72, 0, 75, 56], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 49, [38, 20, 79, 21, 90, 94, 58], ⟨47, true, (16259/100000)⟩⟩, ⟨.polynomial 12, [86, 93, 9, 97, 82, 17, 66], ⟨346, true, (16867/125000)⟩⟩, ⟨.polynomial 50, [83, 12, 26, 13, 5, 89, 65], ⟨168, true, (110463/1000000)⟩⟩, ⟨.polynomial 17, [47, 6, 95, 86, 17, 84, 71], ⟨568, true, (31941/200000)⟩⟩, ⟨.polynomial 18, [42, 85, 91, 89, 93, 87, 66], ⟨456, true, (37773/200000)⟩⟩]
def state16 : List Endpoint := [⟨456, true, (37773/200000)⟩, ⟨568, true, (31941/200000)⟩, ⟨168, true, (110463/1000000)⟩, ⟨346, true, (16867/125000)⟩, ⟨47, true, (16259/100000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨356, true, (30807/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨456, true, (37773/200000)⟩, ⟨568, true, (31941/200000)⟩, ⟨168, true, (110463/1000000)⟩, ⟨346, true, (16867/125000)⟩, ⟨47, true, (16259/100000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨356, true, (30807/200000)⟩, ⟨138, true, (4553/40000)⟩, ⟨269, true, (147243/1000000)⟩, ⟨126, true, (18881/125000)⟩, ⟨29, true, (52381/500000)⟩, ⟨569, true, (320639/1000000)⟩, ⟨259, true, (398453/1000000)⟩, ⟨49, true, (183917/500000)⟩, ⟨48, true, (3959/12500)⟩, ⟨14, true, (19843/50000)⟩, ⟨37, true, (31071/100000)⟩, ⟨127, true, (97853/500000)⟩, ⟨17, true, (148961/1000000)⟩, ⟨27, true, (123243/1000000)⟩, ⟨479, true, (56729/500000)⟩, ⟨16, true, (163981/1000000)⟩, ⟨236, true, (126549/1000000)⟩, ⟨467, true, (36393/250000)⟩, ⟨267, true, (101027/1000000)⟩, ⟨245, true, (14929/40000)⟩, ⟨157, true, (49657/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 20, 21, 22, 23, 24, 25, 26, 28, 31, 34, 35, 36, 43, 48, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [70, 47, 66, 57, 17, 51, 39], ⟨357, true, (85203/500000)⟩⟩, ⟨.polynomial 21, [26, 6, 44, 63, 10, 48, 30], ⟨279, true, (70653/500000)⟩⟩, ⟨.polynomial 22, [75, 14, 16, 61, 13, 2, 33], ⟨56, true, (81833/500000)⟩⟩, ⟨.polynomial 23, [76, 30, 65, 69, 75, 53, 42], ⟨257, true, (66999/500000)⟩⟩, ⟨.polynomial 51, [30, 48, 52, 22, 17, 51, 35], ⟨157, true, (102643/1000000)⟩⟩, ⟨.polynomial 24, [67, 48, 10, 30, 11, 29, 36], ⟨167, true, (2023/20000)⟩⟩, ⟨.polynomial 52, [79, 50, 22, 4, 78, 27, 38], ⟨79, true, (52811/500000)⟩⟩, ⟨.polynomial 26, [11, 26, 54], ⟨14, true, (404551/1000000)⟩⟩]
def state17 : List Endpoint := [⟨14, true, (404551/1000000)⟩, ⟨79, true, (52811/500000)⟩, ⟨167, true, (2023/20000)⟩, ⟨157, true, (102643/1000000)⟩, ⟨257, true, (66999/500000)⟩, ⟨56, true, (81833/500000)⟩, ⟨279, true, (70653/500000)⟩, ⟨357, true, (85203/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [74, 27, 3], ⟨15, true, (86151/250000)⟩⟩, ⟨.polynomial 54, [6, 73, 10], ⟨58, true, (416371/1000000)⟩⟩, ⟨.polynomial 56, [33, 69, 17], ⟨235, true, (23349/62500)⟩⟩, ⟨.polynomial 28, [34, 21, 64], ⟨123, true, (370597/1000000)⟩⟩, ⟨.polynomial 29, [73, 71, 12], ⟨245, true, (74973/200000)⟩⟩, ⟨.polynomial 30, [9, 31, 8], ⟨125, true, (432347/1000000)⟩⟩, ⟨.polynomial 33, [61, 38, 8], ⟨146, true, (169861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 18, 82, 84, 81, 14, 65], ⟨567, true, (101711/1000000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (101711/1000000)⟩, ⟨146, true, (169861/500000)⟩, ⟨125, true, (432347/1000000)⟩, ⟨245, true, (74973/200000)⟩, ⟨123, true, (370597/1000000)⟩, ⟨235, true, (23349/62500)⟩, ⟨58, true, (416371/1000000)⟩, ⟨15, true, (86151/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 23, 13, 85, 31, 72, 65], ⟨468, true, (33079/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [57, 70, 39, 86, 7, 71, 63], ⟨568, true, (80069/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 13, 37, 84, 91, 5, 80], ⟨247, true, (71823/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 14, 38, 85, 90, 78, 29], ⟨267, true, (101179/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 15, 39, 86, 87, 20, 5], ⟨467, true, (74701/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 23, 85, 43, 95, 9, 84], ⟨236, true, (25457/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [57, 29, 81, 0, 42, 39, 88], ⟨67, true, (5043/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [57, 76, 33, 1, 12, 78], ⟨356, true, (77397/500000)⟩⟩]
def state19 : List Endpoint := [⟨356, true, (77397/500000)⟩, ⟨67, true, (5043/40000)⟩, ⟨236, true, (25457/200000)⟩, ⟨467, true, (74701/500000)⟩, ⟨267, true, (101179/1000000)⟩, ⟨247, true, (71823/200000)⟩, ⟨568, true, (80069/500000)⟩, ⟨468, true, (33079/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 24, 83, 85, 96, 16, 15], ⟨16, true, (168903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [58, 25, 84, 86, 87, 11], ⟨126, true, (151811/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 11, 0, 87, 89, 82, 34], ⟨368, true, (95209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [59, 74, 45, 8, 87, 32], ⟨479, true, (113703/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [57, 22, 7, 75, 76, 73, 40], ⟨579, true, (2539/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [57, 72, 1, 8, 102, 100, 40], ⟨27, true, (123357/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [58, 73, 2, 9, 22, 5, 95], ⟨17, true, (152909/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [59, 74, 3, 10, 93, 5, 37], ⟨127, true, (195913/1000000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (195913/1000000)⟩, ⟨17, true, (152909/1000000)⟩, ⟨27, true, (123357/1000000)⟩, ⟨579, true, (2539/20000)⟩, ⟨479, true, (113703/1000000)⟩, ⟨368, true, (95209/1000000)⟩, ⟨126, true, (151811/1000000)⟩, ⟨16, true, (168903/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨127, true, (195913/1000000)⟩, ⟨17, true, (152909/1000000)⟩, ⟨27, true, (123357/1000000)⟩, ⟨579, true, (2539/20000)⟩, ⟨479, true, (113703/1000000)⟩, ⟨368, true, (95209/1000000)⟩, ⟨126, true, (151811/1000000)⟩, ⟨16, true, (168903/1000000)⟩, ⟨356, true, (77397/500000)⟩, ⟨67, true, (5043/40000)⟩, ⟨236, true, (25457/200000)⟩, ⟨467, true, (74701/500000)⟩, ⟨267, true, (101179/1000000)⟩, ⟨568, true, (80069/500000)⟩, ⟨468, true, (33079/250000)⟩, ⟨567, true, (101711/1000000)⟩, ⟨245, true, (74973/200000)⟩, ⟨79, true, (52811/500000)⟩, ⟨167, true, (2023/20000)⟩, ⟨157, true, (102643/1000000)⟩, ⟨257, true, (66999/500000)⟩, ⟨56, true, (81833/500000)⟩, ⟨279, true, (70653/500000)⟩, ⟨47, true, (16259/100000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 25, 26, 27, 28, 29, 30, 36, 37, 38, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 37, [65, 9, 49], ⟨37, true, (12483/40000)⟩⟩, ⟨.polynomial 38, [24, 2, 45], ⟨14, true, (408499/1000000)⟩⟩, ⟨.polynomial 39, [65, 62, 16], ⟨48, true, (79579/250000)⟩⟩, ⟨.polynomial 40, [26, 20, 7], ⟨49, true, (76383/200000)⟩⟩, ⟨.polynomial 41, [25, 64, 17], ⟨58, true, (104201/250000)⟩⟩, ⟨.polynomial 0, [15, 60, 13], ⟨235, true, (375079/1000000)⟩⟩, ⟨.polynomial 42, [16, 12, 56], ⟨123, true, (5814/15625)⟩⟩, ⟨.polynomial 43, [27, 7, 26], ⟨125, true, (216277/500000)⟩⟩]
def state21 : List Endpoint := [⟨125, true, (216277/500000)⟩, ⟨123, true, (5814/15625)⟩, ⟨235, true, (375079/1000000)⟩, ⟨58, true, (104201/250000)⟩, ⟨49, true, (76383/200000)⟩, ⟨48, true, (79579/250000)⟩, ⟨14, true, (408499/1000000)⟩, ⟨37, true, (12483/40000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [63, 62, 21], ⟨258, true, (173069/500000)⟩⟩, ⟨.polynomial 45, [29, 31, 12], ⟨259, true, (201127/500000)⟩⟩, ⟨.polynomial 46, [54, 21, 28], ⟨146, true, (5368/15625)⟩⟩, ⟨.polynomial 47, [26, 14, 52], ⟨569, true, (321661/1000000)⟩⟩, ⟨.polynomial 3, [81, 37, 80, 68, 42], ⟨29, true, (20953/200000)⟩⟩, ⟨.polynomial 4, [71, 68, 70, 5, 44], ⟨126, true, (151839/1000000)⟩⟩, ⟨.polynomial 5, [71, 4, 70, 69, 45], ⟨269, true, (29551/200000)⟩⟩, ⟨.polynomial 48, [8, 67, 74, 68, 49], ⟨138, true, (114069/1000000)⟩⟩]
def state22 : List Endpoint := [⟨138, true, (114069/1000000)⟩, ⟨269, true, (29551/200000)⟩, ⟨126, true, (151839/1000000)⟩, ⟨29, true, (20953/200000)⟩, ⟨569, true, (321661/1000000)⟩, ⟨146, true, (5368/15625)⟩, ⟨259, true, (201127/500000)⟩, ⟨258, true, (173069/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 55, [10, 66, 26, 67, 48], ⟨356, true, (38751/250000)⟩⟩, ⟨.polynomial 49, [33, 18, 65, 19, 75, 79, 45], ⟨47, true, (82339/500000)⟩⟩, ⟨.polynomial 12, [71, 78, 7, 82, 68, 15, 53], ⟨346, true, (13577/100000)⟩⟩, ⟨.polynomial 50, [69, 10, 24, 11, 3, 74, 52], ⟨168, true, (27883/250000)⟩⟩, ⟨.polynomial 17, [41, 4, 80, 71, 15, 70, 58], ⟨568, true, (20207/125000)⟩⟩, ⟨.polynomial 18, [37, 71, 76, 74, 78, 72, 53], ⟨456, true, (23637/125000)⟩⟩, ⟨.polynomial 20, [88, 66, 84, 75, 21, 70, 59], ⟨357, true, (17063/100000)⟩⟩, ⟨.polynomial 21, [35, 47, 64, 81, 8, 67, 50], ⟨279, true, (70703/500000)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (70703/500000)⟩, ⟨357, true, (17063/100000)⟩, ⟨456, true, (23637/125000)⟩, ⟨568, true, (20207/125000)⟩, ⟨168, true, (27883/250000)⟩, ⟨346, true, (13577/100000)⟩, ⟨47, true, (82339/500000)⟩, ⟨356, true, (38751/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 22, [93, 12, 20, 79, 11, 2, 53], ⟨56, true, (82757/500000)⟩⟩, ⟨.polynomial 23, [94, 44, 83, 87, 93, 72, 62], ⟨257, true, (2113/15625)⟩⟩, ⟨.polynomial 51, [42, 68, 71, 26, 16, 70, 55], ⟨157, true, (103243/1000000)⟩⟩, ⟨.polynomial 24, [85, 68, 51, 39, 52, 38, 56], ⟨167, true, (50797/500000)⟩⟩, ⟨.polynomial 52, [97, 70, 26, 4, 96, 32, 58], ⟨79, true, (107571/1000000)⟩⟩, ⟨.polynomial 26, [11, 30, 73], ⟨14, true, (410587/1000000)⟩⟩, ⟨.polynomial 53, [92, 31, 3], ⟨15, true, (10911/31250)⟩⟩, ⟨.polynomial 54, [6, 91, 10], ⟨58, true, (42017/100000)⟩⟩]
def state24 : List Endpoint := [⟨58, true, (42017/100000)⟩, ⟨15, true, (10911/31250)⟩, ⟨14, true, (410587/1000000)⟩, ⟨79, true, (107571/1000000)⟩, ⟨167, true, (50797/500000)⟩, ⟨157, true, (103243/1000000)⟩, ⟨257, true, (2113/15625)⟩, ⟨56, true, (82757/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 56, [42, 87, 15], ⟨235, true, (375289/1000000)⟩⟩, ⟨.polynomial 28, [43, 19, 83], ⟨123, true, (93031/250000)⟩⟩, ⟨.polynomial 29, [91, 89, 12], ⟨245, true, (46887/125000)⟩⟩, ⟨.polynomial 30, [9, 35, 8], ⟨125, true, (108597/250000)⟩⟩, ⟨.polynomial 31, [91, 90, 15], ⟨258, true, (43457/125000)⟩⟩, ⟨.polynomial 33, [81, 48, 9], ⟨146, true, (85999/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [78, 19, 101, 103, 100, 15, 85], ⟨567, true, (12717/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 22, 14, 104, 36, 91, 85], ⟨468, true, (66423/500000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (66423/500000)⟩, ⟨567, true, (12717/125000)⟩, ⟨146, true, (85999/250000)⟩, ⟨258, true, (43457/125000)⟩, ⟨125, true, (108597/250000)⟩, ⟨245, true, (46887/125000)⟩, ⟨123, true, (93031/250000)⟩, ⟨235, true, (375289/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨468, true, (66423/500000)⟩, ⟨567, true, (12717/125000)⟩, ⟨146, true, (85999/250000)⟩, ⟨258, true, (43457/125000)⟩, ⟨125, true, (108597/250000)⟩, ⟨245, true, (46887/125000)⟩, ⟨123, true, (93031/250000)⟩, ⟨235, true, (375289/1000000)⟩, ⟨58, true, (42017/100000)⟩, ⟨15, true, (10911/31250)⟩, ⟨14, true, (410587/1000000)⟩, ⟨79, true, (107571/1000000)⟩, ⟨167, true, (50797/500000)⟩, ⟨157, true, (103243/1000000)⟩, ⟨257, true, (2113/15625)⟩, ⟨56, true, (82757/500000)⟩, ⟨279, true, (70703/500000)⟩, ⟨456, true, (23637/125000)⟩, ⟨168, true, (27883/250000)⟩, ⟨47, true, (82339/500000)⟩, ⟨356, true, (38751/250000)⟩, ⟨138, true, (114069/1000000)⟩, ⟨126, true, (151839/1000000)⟩, ⟨29, true, (20953/200000)⟩, ⟨569, true, (321661/1000000)⟩, ⟨37, true, (12483/40000)⟩, ⟨127, true, (195913/1000000)⟩, ⟨17, true, (152909/1000000)⟩, ⟨27, true, (123357/1000000)⟩, ⟨16, true, (168903/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 26, 27, 28, 39, 40, 41, 42, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [42, 13, 27, 68, 75, 5, 64], ⟨247, true, (179871/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [43, 14, 28, 69, 74, 62, 23], ⟨267, true, (101291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 15, 29, 70, 71, 19, 4], ⟨467, true, (18829/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [44, 21, 69, 32, 79, 9, 68], ⟨236, true, (63737/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [43, 24, 65, 0, 32, 29, 72], ⟨67, true, (63153/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [43, 61, 27, 1, 12, 62], ⟨356, true, (77593/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [43, 23, 67, 69, 80, 16, 15], ⟨16, true, (17033/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [44, 24, 68, 70, 71, 11], ⟨126, true, (152087/1000000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (152087/1000000)⟩, ⟨16, true, (17033/100000)⟩, ⟨356, true, (77593/500000)⟩, ⟨67, true, (63153/500000)⟩, ⟨236, true, (63737/500000)⟩, ⟨467, true, (18829/125000)⟩, ⟨267, true, (101291/1000000)⟩, ⟨247, true, (179871/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [44, 10, 0, 71, 73, 66, 29], ⟨368, true, (19047/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [45, 59, 35, 8, 71, 39], ⟨479, true, (113773/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [43, 22, 7, 60, 61, 59, 34], ⟨579, true, (63551/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [43, 58, 1, 8, 86, 84, 34], ⟨27, true, (123381/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [44, 59, 2, 9, 22, 5, 79], ⟨17, true, (154071/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [45, 60, 3, 10, 77, 5, 44], ⟨127, true, (195969/1000000)⟩⟩, ⟨.polynomial 37, [85, 9, 69], ⟨37, true, (156153/500000)⟩⟩, ⟨.polynomial 38, [34, 2, 65], ⟨14, true, (411749/1000000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (411749/1000000)⟩, ⟨37, true, (156153/500000)⟩, ⟨127, true, (195969/1000000)⟩, ⟨17, true, (154071/1000000)⟩, ⟨27, true, (123381/1000000)⟩, ⟨579, true, (63551/500000)⟩, ⟨479, true, (113773/1000000)⟩, ⟨368, true, (19047/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [85, 82, 16], ⟨48, true, (159423/500000)⟩⟩, ⟨.polynomial 40, [36, 28, 7], ⟨49, true, (193011/500000)⟩⟩, ⟨.polynomial 0, [14, 79, 12], ⟨235, true, (18783/50000)⟩⟩, ⟨.polynomial 42, [15, 11, 75], ⟨123, true, (372561/1000000)⟩⟩, ⟨.polynomial 43, [34, 6, 33], ⟨125, true, (108611/250000)⟩⟩, ⟨.polynomial 45, [35, 37, 10], ⟨259, true, (20187/50000)⟩⟩, ⟨.polynomial 46, [72, 19, 34], ⟨146, true, (172613/500000)⟩⟩, ⟨.polynomial 47, [24, 12, 70], ⟨569, true, (160919/500000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (160919/500000)⟩, ⟨146, true, (172613/500000)⟩, ⟨259, true, (20187/50000)⟩, ⟨125, true, (108611/250000)⟩, ⟨123, true, (372561/1000000)⟩, ⟨235, true, (18783/50000)⟩, ⟨49, true, (193011/500000)⟩, ⟨48, true, (159423/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 4, [88, 85, 87, 3, 61], ⟨126, true, (76047/500000)⟩⟩, ⟨.polynomial 5, [88, 3, 87, 86, 62], ⟨269, true, (36989/250000)⟩⟩, ⟨.polynomial 48, [6, 84, 91, 85, 66], ⟨138, true, (22827/200000)⟩⟩, ⟨.polynomial 55, [8, 83, 23, 84, 65], ⟨356, true, (77619/500000)⟩⟩, ⟨.polynomial 49, [33, 15, 82, 16, 92, 96, 62], ⟨47, true, (2582/15625)⟩⟩, ⟨.polynomial 12, [88, 95, 6, 99, 85, 12, 70], ⟨346, true, (68021/500000)⟩⟩, ⟨.polynomial 50, [86, 33, 21, 9, 3, 91, 69], ⟨168, true, (111981/1000000)⟩⟩, ⟨.polynomial 17, [46, 4, 97, 88, 39, 87, 75], ⟨568, true, (81233/500000)⟩⟩]
def state29 : List Endpoint := [⟨568, true, (81233/500000)⟩, ⟨168, true, (111981/1000000)⟩, ⟨346, true, (68021/500000)⟩, ⟨47, true, (2582/15625)⟩, ⟨356, true, (77619/500000)⟩, ⟨138, true, (22827/200000)⟩, ⟨269, true, (36989/250000)⟩, ⟨126, true, (76047/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨568, true, (81233/500000)⟩, ⟨168, true, (111981/1000000)⟩, ⟨346, true, (68021/500000)⟩, ⟨47, true, (2582/15625)⟩, ⟨356, true, (77619/500000)⟩, ⟨138, true, (22827/200000)⟩, ⟨269, true, (36989/250000)⟩, ⟨126, true, (76047/500000)⟩, ⟨569, true, (160919/500000)⟩, ⟨259, true, (20187/50000)⟩, ⟨49, true, (193011/500000)⟩, ⟨48, true, (159423/500000)⟩, ⟨14, true, (411749/1000000)⟩, ⟨37, true, (156153/500000)⟩, ⟨127, true, (195969/1000000)⟩, ⟨17, true, (154071/1000000)⟩, ⟨27, true, (123381/1000000)⟩, ⟨479, true, (113773/1000000)⟩, ⟨16, true, (17033/100000)⟩, ⟨236, true, (63737/500000)⟩, ⟨467, true, (18829/125000)⟩, ⟨267, true, (101291/1000000)⟩, ⟨245, true, (46887/125000)⟩, ⟨157, true, (103243/1000000)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 17, 18, 19, 20, 22, 25, 28, 29, 30, 37, 45, 55, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [22, 51, 56, 54, 58, 52, 33], ⟨456, true, (189129/1000000)⟩⟩, ⟨.polynomial 20, [68, 46, 64, 55, 14, 50, 39], ⟨357, true, (170667/1000000)⟩⟩, ⟨.polynomial 21, [23, 27, 44, 61, 8, 47, 30], ⟨279, true, (70727/500000)⟩⟩, ⟨.polynomial 22, [73, 11, 13, 59, 27, 2, 33], ⟨56, true, (16601/100000)⟩⟩, ⟨.polynomial 23, [74, 27, 63, 67, 73, 52, 42], ⟨257, true, (67727/500000)⟩⟩, ⟨.polynomial 51, [27, 48, 51, 19, 14, 50, 35], ⟨157, true, (103431/1000000)⟩⟩, ⟨.polynomial 24, [65, 48, 31, 27, 32, 26, 36], ⟨167, true, (6359/62500)⟩⟩, ⟨.polynomial 52, [77, 50, 19, 4, 76, 24, 38], ⟨79, true, (173/1600)⟩⟩]
def state30 : List Endpoint := [⟨79, true, (173/1600)⟩, ⟨167, true, (6359/62500)⟩, ⟨157, true, (103431/1000000)⟩, ⟨257, true, (67727/500000)⟩, ⟨56, true, (16601/100000)⟩, ⟨279, true, (70727/500000)⟩, ⟨357, true, (170667/1000000)⟩, ⟨456, true, (189129/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 26, [11, 23, 53], ⟨14, true, (412319/1000000)⟩⟩, ⟨.polynomial 53, [72, 24, 3], ⟨15, true, (175251/500000)⟩⟩, ⟨.polynomial 54, [6, 71, 10], ⟨58, true, (105369/250000)⟩⟩, ⟨.polynomial 28, [30, 18, 62], ⟨123, true, (46571/125000)⟩⟩, ⟨.polynomial 29, [70, 68, 11], ⟨245, true, (375129/1000000)⟩⟩, ⟨.polynomial 30, [8, 27, 7], ⟨125, true, (217427/500000)⟩⟩, ⟨.polynomial 31, [70, 69, 14], ⟨258, true, (174233/500000)⟩⟩, ⟨.polynomial 33, [60, 35, 8], ⟨146, true, (10793/31250)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (10793/31250)⟩, ⟨258, true, (174233/500000)⟩, ⟨125, true, (217427/500000)⟩, ⟨245, true, (375129/1000000)⟩, ⟨123, true, (46571/125000)⟩, ⟨58, true, (105369/250000)⟩, ⟨15, true, (175251/500000)⟩, ⟨14, true, (412319/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 18, 80, 82, 79, 14, 64], ⟨567, true, (101741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 21, 13, 83, 28, 70, 64], ⟨468, true, (133/1000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 12, 33, 81, 88, 5, 77], ⟨247, true, (179959/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 13, 34, 82, 87, 75, 26], ⟨267, true, (101327/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 14, 35, 83, 84, 19, 4], ⟨467, true, (151003/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 22, 82, 39, 92, 9, 81], ⟨236, true, (15941/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [56, 26, 78, 0, 38, 35, 85], ⟨67, true, (126349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [55, 22, 79, 81, 92, 14, 13], ⟨16, true, (34149/200000)⟩⟩]
def state32 : List Endpoint := [⟨16, true, (34149/200000)⟩, ⟨67, true, (126349/1000000)⟩, ⟨236, true, (15941/125000)⟩, ⟨467, true, (151003/1000000)⟩, ⟨267, true, (101327/1000000)⟩, ⟨247, true, (179959/500000)⟩, ⟨468, true, (133/1000)⟩, ⟨567, true, (101741/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [56, 23, 80, 82, 83, 10], ⟨126, true, (152149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 9, 0, 83, 85, 78, 30], ⟨368, true, (47621/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [57, 71, 40, 7, 83, 51], ⟨479, true, (113793/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [55, 20, 6, 72, 73, 71, 35], ⟨579, true, (15891/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [55, 70, 1, 7, 98, 96, 52], ⟨27, true, (30847/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [56, 71, 2, 8, 20, 5, 91], ⟨17, true, (30881/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [57, 72, 3, 9, 89, 5, 56], ⟨127, true, (97991/500000)⟩⟩, ⟨.polynomial 37, [97, 8, 81], ⟨37, true, (312349/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (312349/1000000)⟩, ⟨127, true, (97991/500000)⟩, ⟨17, true, (30881/200000)⟩, ⟨27, true, (30847/250000)⟩, ⟨579, true, (15891/125000)⟩, ⟨479, true, (113793/1000000)⟩, ⟨368, true, (47621/500000)⟩, ⟨126, true, (152149/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨37, true, (312349/1000000)⟩, ⟨127, true, (97991/500000)⟩, ⟨17, true, (30881/200000)⟩, ⟨27, true, (30847/250000)⟩, ⟨579, true, (15891/125000)⟩, ⟨479, true, (113793/1000000)⟩, ⟨368, true, (47621/500000)⟩, ⟨126, true, (152149/1000000)⟩, ⟨16, true, (34149/200000)⟩, ⟨236, true, (15941/125000)⟩, ⟨467, true, (151003/1000000)⟩, ⟨267, true, (101327/1000000)⟩, ⟨468, true, (133/1000)⟩, ⟨567, true, (101741/1000000)⟩, ⟨258, true, (174233/500000)⟩, ⟨245, true, (375129/1000000)⟩, ⟨58, true, (105369/250000)⟩, ⟨79, true, (173/1600)⟩, ⟨167, true, (6359/62500)⟩, ⟨157, true, (103431/1000000)⟩, ⟨257, true, (67727/500000)⟩, ⟨56, true, (16601/100000)⟩, ⟨279, true, (70727/500000)⟩, ⟨47, true, (2582/15625)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 19, 21, 24, 25, 26, 27, 28, 29, 35, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [23, 2, 45], ⟨14, true, (412653/1000000)⟩⟩, ⟨.polynomial 39, [65, 62, 13], ⟨48, true, (319/1000)⟩⟩, ⟨.polynomial 40, [25, 19, 7], ⟨49, true, (193583/500000)⟩⟩, ⟨.polynomial 42, [12, 10, 54], ⟨123, true, (372677/1000000)⟩⟩, ⟨.polynomial 43, [24, 5, 23], ⟨125, true, (434867/1000000)⟩⟩, ⟨.polynomial 45, [25, 27, 9], ⟨259, true, (101009/250000)⟩⟩, ⟨.polynomial 57, [25, 19, 24], ⟨156, true, (76729/250000)⟩⟩, ⟨.polynomial 47, [20, 11, 49], ⟨569, true, (321869/1000000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (321869/1000000)⟩, ⟨156, true, (76729/250000)⟩, ⟨259, true, (101009/250000)⟩, ⟨125, true, (434867/1000000)⟩, ⟨123, true, (372677/1000000)⟩, ⟨49, true, (193583/500000)⟩, ⟨48, true, (319/1000)⟩, ⟨14, true, (412653/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 4, [67, 64, 66, 3, 40], ⟨126, true, (152151/1000000)⟩⟩, ⟨.polynomial 5, [67, 3, 66, 65, 41], ⟨269, true, (36999/250000)⟩⟩, ⟨.polynomial 48, [6, 63, 70, 64, 45], ⟨138, true, (114151/1000000)⟩⟩, ⟨.polynomial 49, [26, 13, 60, 14, 70, 74, 40], ⟨47, true, (82703/500000)⟩⟩, ⟨.polynomial 58, [64, 73, 5, 77, 63, 28, 48], ⟨356, true, (7769/50000)⟩⟩, ⟨.polynomial 50, [64, 27, 19, 8, 2, 69, 47], ⟨168, true, (112141/1000000)⟩⟩, ⟨.polynomial 17, [35, 3, 75, 66, 30, 65, 53], ⟨568, true, (8137/50000)⟩⟩, ⟨.polynomial 18, [30, 66, 71, 69, 73, 67, 48], ⟨456, true, (189133/1000000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (189133/1000000)⟩, ⟨568, true, (8137/50000)⟩, ⟨168, true, (112141/1000000)⟩, ⟨356, true, (7769/50000)⟩, ⟨47, true, (82703/500000)⟩, ⟨138, true, (114151/1000000)⟩, ⟨269, true, (36999/250000)⟩, ⟨126, true, (152151/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 21, [27, 41, 58, 75, 6, 61, 44], ⟨279, true, (28293/200000)⟩⟩, ⟨.polynomial 22, [87, 9, 14, 73, 41, 1, 47], ⟨56, true, (166141/1000000)⟩⟩, ⟨.polynomial 23, [88, 37, 77, 81, 87, 66, 56], ⟨257, true, (33881/250000)⟩⟩, ⟨.polynomial 51, [34, 62, 65, 20, 13, 64, 49], ⟨157, true, (103467/1000000)⟩⟩, ⟨.polynomial 24, [79, 62, 45, 31, 46, 30, 50], ⟨167, true, (101789/1000000)⟩⟩, ⟨.polynomial 52, [91, 64, 20, 4, 90, 26, 52], ⟨79, true, (54139/500000)⟩⟩, ⟨.polynomial 26, [10, 24, 67], ⟨14, true, (412811/1000000)⟩⟩, ⟨.polynomial 53, [86, 25, 3], ⟨15, true, (43859/125000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (43859/125000)⟩, ⟨14, true, (412811/1000000)⟩, ⟨79, true, (54139/500000)⟩, ⟨167, true, (101789/1000000)⟩, ⟨157, true, (103467/1000000)⟩, ⟨257, true, (33881/250000)⟩, ⟨56, true, (166141/1000000)⟩, ⟨279, true, (28293/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [6, 85, 9], ⟨58, true, (421881/1000000)⟩⟩, ⟨.polynomial 28, [34, 16, 76], ⟨123, true, (372679/1000000)⟩⟩, ⟨.polynomial 29, [84, 82, 10], ⟨245, true, (375133/1000000)⟩⟩, ⟨.polynomial 30, [8, 28, 7], ⟨125, true, (434973/1000000)⟩⟩, ⟨.polynomial 31, [84, 83, 13], ⟨258, true, (17437/50000)⟩⟩, ⟨.polynomial 32, [10, 12, 33], ⟨259, true, (404117/1000000)⟩⟩, ⟨.polynomial 33, [75, 40, 9], ⟨146, true, (5403/15625)⟩⟩, ⟨.polynomial 59, [11, 44, 10], ⟨156, true, (306997/1000000)⟩⟩]
def state37 : List Endpoint := [⟨156, true, (306997/1000000)⟩, ⟨146, true, (5403/15625)⟩, ⟨259, true, (404117/1000000)⟩, ⟨258, true, (17437/50000)⟩, ⟨125, true, (434973/1000000)⟩, ⟨245, true, (375133/1000000)⟩, ⟨123, true, (372679/1000000)⟩, ⟨58, true, (421881/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 19, 14, 98, 30, 85, 79], ⟨468, true, (16633/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 13, 35, 96, 103, 6, 92], ⟨247, true, (11249/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 14, 36, 97, 102, 90, 25], ⟨267, true, (20267/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [72, 15, 37, 98, 99, 19, 4], ⟨467, true, (151111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 22, 97, 44, 107, 10, 96], ⟨236, true, (63771/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [71, 24, 93, 0, 40, 37, 100], ⟨67, true, (126361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 22, 94, 96, 107, 15, 14], ⟨16, true, (170861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [71, 23, 95, 97, 98, 11], ⟨126, true, (30433/200000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (30433/200000)⟩, ⟨16, true, (170861/1000000)⟩, ⟨67, true, (126361/1000000)⟩, ⟨236, true, (63771/500000)⟩, ⟨467, true, (151111/1000000)⟩, ⟨267, true, (20267/200000)⟩, ⟨247, true, (11249/31250)⟩, ⟨468, true, (16633/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨126, true, (30433/200000)⟩, ⟨16, true, (170861/1000000)⟩, ⟨67, true, (126361/1000000)⟩, ⟨236, true, (63771/500000)⟩, ⟨467, true, (151111/1000000)⟩, ⟨267, true, (20267/200000)⟩, ⟨247, true, (11249/31250)⟩, ⟨468, true, (16633/125000)⟩, ⟨156, true, (306997/1000000)⟩, ⟨146, true, (5403/15625)⟩, ⟨259, true, (404117/1000000)⟩, ⟨258, true, (17437/50000)⟩, ⟨245, true, (375133/1000000)⟩, ⟨58, true, (421881/1000000)⟩, ⟨14, true, (412811/1000000)⟩, ⟨79, true, (54139/500000)⟩, ⟨167, true, (101789/1000000)⟩, ⟨157, true, (103467/1000000)⟩, ⟨257, true, (33881/250000)⟩, ⟨56, true, (166141/1000000)⟩, ⟨279, true, (28293/200000)⟩, ⟨456, true, (189133/1000000)⟩, ⟨47, true, (82703/500000)⟩, ⟨138, true, (114151/1000000)⟩, ⟨569, true, (321869/1000000)⟩, ⟨127, true, (97991/500000)⟩, ⟨567, true, (101741/1000000)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 32, 41, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [35, 21, 59, 61, 60, 10], ⟨269, true, (148007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [35, 10, 1, 62, 64, 57, 24], ⟨368, true, (23811/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [36, 50, 27, 8, 62, 30], ⟨479, true, (56899/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [34, 19, 7, 51, 52, 50, 27], ⟨579, true, (127133/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [34, 49, 1, 8, 77, 75, 31], ⟨27, true, (12339/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [35, 50, 2, 9, 19, 6, 70], ⟨17, true, (309/2000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [36, 51, 3, 10, 68, 6, 35], ⟨127, true, (39197/200000)⟩⟩, ⟨.polynomial 37, [76, 9, 60], ⟨37, true, (312361/1000000)⟩⟩]
def state39 : List Endpoint := [⟨37, true, (312361/1000000)⟩, ⟨127, true, (39197/200000)⟩, ⟨17, true, (309/2000)⟩, ⟨27, true, (12339/100000)⟩, ⟨579, true, (127133/1000000)⟩, ⟨479, true, (56899/500000)⟩, ⟨368, true, (23811/250000)⟩, ⟨269, true, (148007/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [30, 2, 56], ⟨14, true, (206453/500000)⟩⟩, ⟨.polynomial 39, [76, 73, 16], ⟨48, true, (39883/125000)⟩⟩, ⟨.polynomial 40, [32, 25, 7], ⟨49, true, (193741/500000)⟩⟩, ⟨.polynomial 42, [14, 11, 65], ⟨123, true, (372707/1000000)⟩⟩, ⟨.polynomial 43, [30, 5, 29], ⟨125, true, (13593/31250)⟩⟩, ⟨.polynomial 45, [31, 33, 9], ⟨259, true, (202061/500000)⟩⟩, ⟨.polynomial 46, [62, 18, 30], ⟨146, true, (3459/10000)⟩⟩, ⟨.polynomial 47, [41, 11, 60], ⟨569, true, (160937/500000)⟩⟩]
def state40 : List Endpoint := [⟨569, true, (160937/500000)⟩, ⟨146, true, (3459/10000)⟩, ⟨259, true, (202061/500000)⟩, ⟨125, true, (13593/31250)⟩, ⟨123, true, (372707/1000000)⟩, ⟨49, true, (193741/500000)⟩, ⟨48, true, (39883/125000)⟩, ⟨14, true, (206453/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 4, [78, 75, 77, 3, 51], ⟨126, true, (76083/500000)⟩⟩, ⟨.polynomial 48, [5, 73, 80, 74, 55], ⟨138, true, (22831/200000)⟩⟩, ⟨.polynomial 49, [30, 12, 70, 13, 80, 84, 50], ⟨47, true, (3309/20000)⟩⟩, ⟨.polynomial 12, [76, 83, 4, 87, 73, 9, 58], ⟨346, true, (17019/125000)⟩⟩, ⟨.polynomial 58, [75, 84, 28, 88, 74, 33, 59], ⟨356, true, (1943/12500)⟩⟩, ⟨.polynomial 50, [75, 32, 19, 8, 3, 80, 58], ⟨168, true, (11219/100000)⟩⟩, ⟨.polynomial 17, [41, 4, 86, 77, 35, 76, 64], ⟨568, true, (162821/1000000)⟩⟩, ⟨.polynomial 18, [35, 77, 82, 80, 84, 78, 59], ⟨456, true, (94567/500000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (94567/500000)⟩, ⟨568, true, (162821/1000000)⟩, ⟨168, true, (11219/100000)⟩, ⟨356, true, (1943/12500)⟩, ⟨346, true, (17019/125000)⟩, ⟨47, true, (3309/20000)⟩, ⟨138, true, (22831/200000)⟩, ⟨126, true, (76083/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 20, [94, 72, 90, 81, 16, 76, 65], ⟨357, true, (42669/250000)⟩⟩, ⟨.polynomial 21, [30, 53, 70, 87, 24, 73, 56], ⟨279, true, (35367/250000)⟩⟩, ⟨.polynomial 22, [99, 10, 15, 85, 53, 2, 59], ⟨56, true, (166177/1000000)⟩⟩, ⟨.polynomial 23, [100, 44, 89, 93, 99, 78, 68], ⟨257, true, (135537/1000000)⟩⟩, ⟨.polynomial 51, [40, 74, 77, 21, 14, 76, 61], ⟨157, true, (103477/1000000)⟩⟩, ⟨.polynomial 24, [91, 74, 57, 34, 58, 33, 62], ⟨167, true, (50901/500000)⟩⟩, ⟨.polynomial 52, [103, 76, 21, 4, 102, 27, 64], ⟨79, true, (108321/1000000)⟩⟩, ⟨.polynomial 26, [12, 25, 79], ⟨14, true, (8259/20000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (8259/20000)⟩, ⟨79, true, (108321/1000000)⟩, ⟨167, true, (50901/500000)⟩, ⟨157, true, (103477/1000000)⟩, ⟨257, true, (135537/1000000)⟩, ⟨56, true, (166177/1000000)⟩, ⟨279, true, (35367/250000)⟩, ⟨357, true, (42669/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨14, true, (8259/20000)⟩, ⟨79, true, (108321/1000000)⟩, ⟨167, true, (50901/500000)⟩, ⟨157, true, (103477/1000000)⟩, ⟨257, true, (135537/1000000)⟩, ⟨56, true, (166177/1000000)⟩, ⟨279, true, (35367/250000)⟩, ⟨357, true, (42669/250000)⟩, ⟨456, true, (94567/500000)⟩, ⟨568, true, (162821/1000000)⟩, ⟨168, true, (11219/100000)⟩, ⟨356, true, (1943/12500)⟩, ⟨346, true, (17019/125000)⟩, ⟨47, true, (3309/20000)⟩, ⟨126, true, (76083/500000)⟩, ⟨569, true, (160937/500000)⟩, ⟨48, true, (39883/125000)⟩, ⟨127, true, (39197/200000)⟩, ⟨17, true, (309/2000)⟩, ⟨368, true, (23811/250000)⟩, ⟨16, true, (170861/1000000)⟩, ⟨236, true, (63771/500000)⟩, ⟨467, true, (151111/1000000)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 22, 25, 26, 30, 33, 35, 36, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [60, 18, 3], ⟨15, true, (350977/1000000)⟩⟩, ⟨.polynomial 54, [6, 59, 10], ⟨58, true, (210999/500000)⟩⟩, ⟨.polynomial 28, [23, 16, 50], ⟨123, true, (93177/250000)⟩⟩, ⟨.polynomial 29, [58, 56, 11], ⟨245, true, (187567/500000)⟩⟩, ⟨.polynomial 30, [8, 21, 7], ⟨125, true, (434999/1000000)⟩⟩, ⟨.polynomial 31, [58, 57, 14], ⟨258, true, (348821/1000000)⟩⟩, ⟨.polynomial 33, [49, 28, 8], ⟨146, true, (345913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [46, 19, 68, 70, 67, 14, 53], ⟨567, true, (50871/500000)⟩⟩]
def state43 : List Endpoint := [⟨567, true, (50871/500000)⟩, ⟨146, true, (345913/1000000)⟩, ⟨258, true, (348821/1000000)⟩, ⟨125, true, (434999/1000000)⟩, ⟨245, true, (187567/500000)⟩, ⟨123, true, (93177/250000)⟩, ⟨58, true, (210999/500000)⟩, ⟨15, true, (350977/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 19, 13, 71, 24, 58, 53], ⟨468, true, (13309/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [44, 12, 27, 69, 75, 5, 65], ⟨247, true, (179991/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [45, 13, 28, 70, 74, 63, 24], ⟨267, true, (101337/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 14, 29, 71, 72, 19, 4], ⟨467, true, (75571/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 22, 70, 32, 79, 9, 69], ⟨236, true, (63773/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [44, 21, 66, 68, 78, 13, 12], ⟨16, true, (85447/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [45, 22, 67, 69, 70, 9], ⟨126, true, (152169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [45, 58, 32, 5, 69, 39], ⟨479, true, (569/5000)⟩⟩]
def state44 : List Endpoint := [⟨479, true, (569/5000)⟩, ⟨126, true, (152169/1000000)⟩, ⟨16, true, (85447/500000)⟩, ⟨236, true, (63773/500000)⟩, ⟨467, true, (75571/500000)⟩, ⟨267, true, (101337/1000000)⟩, ⟨247, true, (179991/500000)⟩, ⟨468, true, (13309/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [43, 18, 4, 59, 60, 58, 31], ⟨579, true, (63567/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [43, 57, 1, 5, 83, 81, 40], ⟨27, true, (123391/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [44, 58, 2, 6, 18, 4, 77], ⟨17, true, (77263/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [45, 59, 3, 7, 75, 4, 44], ⟨127, true, (97993/500000)⟩⟩, ⟨.polynomial 38, [33, 1, 63], ⟨14, true, (25811/62500)⟩⟩, ⟨.polynomial 39, [82, 79, 12], ⟨48, true, (31909/100000)⟩⟩, ⟨.polynomial 40, [35, 23, 6], ⟨49, true, (387571/1000000)⟩⟩, ⟨.polynomial 42, [10, 8, 71], ⟨123, true, (74543/200000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (74543/200000)⟩, ⟨49, true, (387571/1000000)⟩, ⟨48, true, (31909/100000)⟩, ⟨14, true, (25811/62500)⟩, ⟨127, true, (97993/500000)⟩, ⟨17, true, (77263/500000)⟩, ⟨27, true, (123391/1000000)⟩, ⟨579, true, (63567/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 43, [28, 4, 27], ⟨125, true, (87/200)⟩⟩, ⟨.polynomial 45, [29, 31, 8], ⟨259, true, (404139/1000000)⟩⟩, ⟨.polynomial 57, [29, 18, 28], ⟨156, true, (307021/1000000)⟩⟩, ⟨.polynomial 47, [19, 10, 67], ⟨569, true, (80469/250000)⟩⟩, ⟨.polynomial 5, [83, 2, 82, 81, 59], ⟨269, true, (14801/100000)⟩⟩, ⟨.polynomial 48, [5, 79, 86, 80, 62], ⟨138, true, (28539/250000)⟩⟩, ⟨.polynomial 49, [26, 11, 77, 12, 86, 90, 58], ⟨47, true, (82731/500000)⟩⟩, ⟨.polynomial 58, [80, 89, 4, 93, 79, 29, 65], ⟨356, true, (77729/500000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (77729/500000)⟩, ⟨47, true, (82731/500000)⟩, ⟨138, true, (28539/250000)⟩, ⟨269, true, (14801/100000)⟩, ⟨569, true, (80469/250000)⟩, ⟨156, true, (307021/1000000)⟩, ⟨259, true, (404139/1000000)⟩, ⟨125, true, (87/200)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨356, true, (77729/500000)⟩, ⟨47, true, (82731/500000)⟩, ⟨138, true, (28539/250000)⟩, ⟨269, true, (14801/100000)⟩, ⟨569, true, (80469/250000)⟩, ⟨259, true, (404139/1000000)⟩, ⟨125, true, (87/200)⟩, ⟨123, true, (74543/200000)⟩, ⟨49, true, (387571/1000000)⟩, ⟨48, true, (31909/100000)⟩, ⟨14, true, (25811/62500)⟩, ⟨127, true, (97993/500000)⟩, ⟨17, true, (77263/500000)⟩, ⟨27, true, (123391/1000000)⟩, ⟨579, true, (63567/500000)⟩, ⟨479, true, (569/5000)⟩, ⟨16, true, (85447/500000)⟩, ⟨467, true, (75571/500000)⟩, ⟨267, true, (101337/1000000)⟩, ⟨567, true, (50871/500000)⟩, ⟨258, true, (348821/1000000)⟩, ⟨245, true, (187567/500000)⟩, ⟨58, true, (210999/500000)⟩, ⟨157, true, (103477/1000000)⟩, ⟨56, true, (166177/1000000)⟩, ⟨456, true, (94567/500000)⟩, ⟨368, true, (23811/250000)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 24, 26, 28, 30, 35, 37, 40, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 50, [50, 20, 26, 6, 2, 54, 36], ⟨168, true, (112203/1000000)⟩⟩, ⟨.polynomial 17, [25, 3, 60, 52, 23, 51, 42], ⟨568, true, (162843/1000000)⟩⟩, ⟨.polynomial 21, [20, 30, 45, 59, 5, 47, 33], ⟨279, true, (141469/1000000)⟩⟩, ⟨.polynomial 22, [69, 7, 11, 57, 30, 28, 36], ⟨56, true, (166187/1000000)⟩⟩, ⟨.polynomial 23, [70, 27, 61, 65, 69, 52, 44], ⟨257, true, (135541/1000000)⟩⟩, ⟨.polynomial 51, [26, 49, 51, 16, 10, 50, 38], ⟨157, true, (103479/1000000)⟩⟩, ⟨.polynomial 24, [63, 49, 34, 24, 35, 23, 39], ⟨167, true, (50903/500000)⟩⟩, ⟨.polynomial 52, [73, 51, 17, 4, 72, 22, 41], ⟨79, true, (108333/1000000)⟩⟩]
def state47 : List Endpoint := [⟨79, true, (108333/1000000)⟩, ⟨167, true, (50903/500000)⟩, ⟨157, true, (103479/1000000)⟩, ⟨257, true, (135541/1000000)⟩, ⟨56, true, (166187/1000000)⟩, ⟨279, true, (141469/1000000)⟩, ⟨568, true, (162843/1000000)⟩, ⟨168, true, (112203/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 26, [9, 20, 53], ⟨14, true, (103247/250000)⟩⟩, ⟨.polynomial 60, [10, 1, 24], ⟨49, true, (77519/200000)⟩⟩, ⟨.polynomial 53, [71, 22, 4], ⟨15, true, (70201/200000)⟩⟩, ⟨.polynomial 54, [7, 70, 9], ⟨58, true, (42203/100000)⟩⟩, ⟨.polynomial 30, [7, 23, 6], ⟨125, true, (217503/500000)⟩⟩, ⟨.polynomial 33, [58, 30, 6], ⟨146, true, (86487/250000)⟩⟩, ⟨.polynomial 59, [8, 33, 7], ⟨156, true, (307027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 15, 11, 79, 24, 67, 62], ⟨468, true, (1331/10000)⟩⟩]
def state48 : List Endpoint := [⟨468, true, (1331/10000)⟩, ⟨156, true, (307027/1000000)⟩, ⟨146, true, (86487/250000)⟩, ⟨125, true, (217503/500000)⟩, ⟨58, true, (42203/100000)⟩, ⟨15, true, (70201/200000)⟩, ⟨49, true, (77519/200000)⟩, ⟨14, true, (103247/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 10, 28, 77, 78, 41, 2], ⟨467, true, (151151/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 16, 76, 33, 84, 24, 75], ⟨236, true, (127547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [53, 43, 72, 74, 83, 9, 7], ⟨16, true, (170903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [54, 44, 73, 75, 76, 6], ⟨126, true, (15217/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [50, 63, 35, 3, 11, 1, 80], ⟨17, true, (77267/500000)⟩⟩, ⟨.polynomial 39, [83, 80, 5], ⟨48, true, (3191/10000)⟩⟩, ⟨.polynomial 61, [83, 1, 16], ⟨15, true, (351013/1000000)⟩⟩, ⟨.polynomial 42, [5, 3, 73], ⟨123, true, (372717/1000000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (372717/1000000)⟩, ⟨15, true, (351013/1000000)⟩, ⟨48, true, (3191/10000)⟩, ⟨17, true, (77267/500000)⟩, ⟨126, true, (15217/100000)⟩, ⟨16, true, (170903/1000000)⟩, ⟨236, true, (127547/1000000)⟩, ⟨467, true, (151151/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨123, true, (372717/1000000)⟩, ⟨15, true, (351013/1000000)⟩, ⟨48, true, (3191/10000)⟩, ⟨17, true, (77267/500000)⟩, ⟨236, true, (127547/1000000)⟩, ⟨467, true, (151151/1000000)⟩, ⟨156, true, (307027/1000000)⟩, ⟨58, true, (42203/100000)⟩, ⟨49, true, (77519/200000)⟩, ⟨167, true, (50903/500000)⟩, ⟨157, true, (103479/1000000)⟩, ⟨56, true, (166187/1000000)⟩, ⟨279, true, (141469/1000000)⟩, ⟨269, true, (14801/100000)⟩, ⟨569, true, (80469/250000)⟩, ⟨27, true, (123391/1000000)⟩, ⟨579, true, (63567/500000)⟩, ⟨479, true, (569/5000)⟩, ⟨267, true, (101337/1000000)⟩, ⟨567, true, (50871/500000)⟩, ⟨245, true, (187567/500000)⟩, ⟨456, true, (94567/500000)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 6, 7, 9, 12, 14, 17, 18, 20, 21, 27, 28, 37, 38, 39, 42, 43, 45, 49, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 46, [38, 5, 9], ⟨146, true, (345957/1000000)⟩⟩, ⟨.polynomial 48, [1, 45, 51, 46, 31], ⟨138, true, (114157/1000000)⟩⟩, ⟨.polynomial 49, [22, 5, 43, 17, 51, 55, 28], ⟨47, true, (33093/200000)⟩⟩, ⟨.polynomial 12, [48, 54, 2, 58, 45, 5, 34], ⟨346, true, (34041/250000)⟩⟩, ⟨.polynomial 58, [47, 55, 10, 59, 46, 11, 35], ⟨356, true, (77731/500000)⟩⟩, ⟨.polynomial 17, [16, 3, 56, 48, 12, 47, 39], ⟨568, true, (3257/20000)⟩⟩, ⟨.polynomial 62, [29, 10, 30, 2, 53, 48, 34], ⟨369, true, (103059/1000000)⟩⟩, ⟨.polynomial 22, [65, 21, 15, 53, 29, 28, 34], ⟨56, true, (166189/1000000)⟩⟩]
def state50 : List Endpoint := [⟨56, true, (166189/1000000)⟩, ⟨369, true, (103059/1000000)⟩, ⟨568, true, (3257/20000)⟩, ⟨356, true, (77731/500000)⟩, ⟨346, true, (34041/250000)⟩, ⟨47, true, (33093/200000)⟩, ⟨138, true, (114157/1000000)⟩, ⟨146, true, (345957/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 23, [66, 18, 57, 61, 65, 48, 41], ⟨257, true, (67771/500000)⟩⟩, ⟨.polynomial 24, [58, 45, 32, 27, 33, 14, 36], ⟨167, true, (101807/1000000)⟩⟩, ⟨.polynomial 26, [7, 13, 48], ⟨14, true, (412999/1000000)⟩⟩, ⟨.polynomial 54, [3, 62, 5], ⟨58, true, (422039/1000000)⟩⟩, ⟨.polynomial 63, [16, 25, 5], ⟨239, true, (47327/125000)⟩⟩, ⟨.polynomial 32, [4, 25, 29], ⟨259, true, (80829/200000)⟩⟩, ⟨.polynomial 33, [52, 19, 4], ⟨146, true, (172979/500000)⟩⟩, ⟨.polynomial 59, [25, 34, 5], ⟨156, true, (76757/250000)⟩⟩]
def state51 : List Endpoint := [⟨156, true, (76757/250000)⟩, ⟨146, true, (172979/500000)⟩, ⟨259, true, (80829/200000)⟩, ⟨239, true, (47327/125000)⟩, ⟨58, true, (422039/1000000)⟩, ⟨14, true, (412999/1000000)⟩, ⟨167, true, (101807/1000000)⟩, ⟨257, true, (67771/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 11, 8, 72, 18, 60, 55], ⟨468, true, (66551/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [49, 27, 20, 70, 71, 38, 2], ⟨467, true, (75577/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [47, 39, 64, 66, 75, 7, 19], ⟨16, true, (34181/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [44, 55, 36, 1, 8, 0, 71], ⟨17, true, (19317/125000)⟩⟩, ⟨.polynomial 36, [76, 1, 62], ⟨13, true, (71381/200000)⟩⟩, ⟨.polynomial 38, [18, 1, 59], ⟨14, true, (413001/1000000)⟩⟩, ⟨.polynomial 39, [76, 73, 5], ⟨48, true, (159551/500000)⟩⟩, ⟨.polynomial 49, [43, 3, 64, 38, 72, 76, 49], ⟨47, true, (82733/500000)⟩⟩]
def state52 : List Endpoint := [⟨47, true, (82733/500000)⟩, ⟨48, true, (159551/500000)⟩, ⟨14, true, (413001/1000000)⟩, ⟨13, true, (71381/200000)⟩, ⟨17, true, (19317/125000)⟩, ⟨16, true, (34181/200000)⟩, ⟨467, true, (75577/500000)⟩, ⟨468, true, (66551/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨47, true, (82733/500000)⟩, ⟨48, true, (159551/500000)⟩, ⟨14, true, (413001/1000000)⟩, ⟨13, true, (71381/200000)⟩, ⟨17, true, (19317/125000)⟩, ⟨156, true, (76757/250000)⟩, ⟨259, true, (80829/200000)⟩, ⟨239, true, (47327/125000)⟩, ⟨58, true, (422039/1000000)⟩, ⟨123, true, (372717/1000000)⟩, ⟨236, true, (127547/1000000)⟩, ⟨279, true, (141469/1000000)⟩, ⟨269, true, (14801/100000)⟩, ⟨569, true, (80469/250000)⟩, ⟨579, true, (63567/500000)⟩, ⟨479, true, (569/5000)⟩, ⟨267, true, (101337/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 8, 10, 11, 12, 24, 28, 36, 37, 38, 40, 41, 42, 52, 55, 60, 61, 62, 66, 67, 68, 70, 71, 73, 75, 77, 79, 81, 82] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 58, [23, 28, 5, 30, 22, 8, 18], ⟨356, true, (19433/125000)⟩⟩, ⟨.polynomial 52, [33, 21, 3, 12, 32, 16, 18], ⟨79, true, (108337/1000000)⟩⟩, ⟨.polynomial 26, [2, 6, 23], ⟨14, true, (206501/500000)⟩⟩, ⟨.polynomial 64, [32, 1, 17], ⟨59, true, (328471/1000000)⟩⟩, ⟨.polynomial 56, [14, 29, 3], ⟨235, true, (376011/1000000)⟩⟩]
def state53 : List Endpoint := [⟨235, true, (376011/1000000)⟩, ⟨59, true, (328471/1000000)⟩, ⟨14, true, (206501/500000)⟩, ⟨79, true, (108337/1000000)⟩, ⟨356, true, (19433/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-71381/200000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-159551/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-206501/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-328471/1000000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-376011/1000000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-47327/125000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-372717/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-80829/200000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-127547/1000000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-14801/100000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-141469/1000000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-101337/1000000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-80469/250000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (71381/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((71381/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (159551/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((159551/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (206501/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((206501/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (328471/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((328471/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (376011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((376011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (47327/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((47327/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (372717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((372717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (80829/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((80829/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (127547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((127547/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (14801/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((14801/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (141469/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((141469/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (101337/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((101337/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (80469/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((80469/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(463493/1000000)), ((31/251),(220939/500000)), ((274371/500000),(220/251)), ((217211/500000),(220/251)), ((529671/1000000),(220/251)), ((109903/200000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((2673/10000),(110777/200000)), ((49691/100000),(156699/200000)), ((22451/31250),1), ((31/251),(557393/1000000)), ((31/251),(232837/500000)), ((743473/1000000),1)]

def box0 : Box := [((31/251),(463493/1000000)), ((31/251),(125121/250000)), ((529671/1000000),(220/251)), ((5391/12500),(220/251)), ((529671/1000000),(220/251)), ((536507/1000000),(220/251)), ((255929/1000000),(161721/250000)), ((31/251),(514461/1000000)), ((105287/500000),(110777/200000)), ((55023/125000),(156699/200000)), ((702049/1000000),1), ((31/251),(557393/1000000)), ((31/251),(501739/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(234649/500000)⟩, ⟨0,5,true,(265351/500000)⟩, ⟨1,3,true,(5391/12500)⟩, ⟨1,11,false,(557393/1000000)⟩, ⟨2,0,false,(463493/1000000)⟩, ⟨2,5,true,(536507/1000000)⟩, ⟨3,12,false,(501739/1000000)⟩, ⟨4,1,false,(125121/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(463493/1000000)), ((31/251),(225629/500000)), ((274371/500000),(220/251)), ((5391/12500),(220/251)), ((529671/1000000),(220/251)), ((271963/500000),(220/251)), ((255929/1000000),(161721/250000)), ((169387/1000000),(514461/1000000)), ((105287/500000),(110777/200000)), ((55023/125000),(156699/200000)), ((22451/31250),1), ((31/251),(557393/1000000)), ((31/251),(9447/20000)), ((741199/1000000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(497879/1000000)⟩, ⟨6,1,false,(225629/500000)⟩, ⟨6,2,true,(274371/500000)⟩, ⟨7,13,true,(741199/1000000)⟩, ⟨8,5,true,(271963/500000)⟩, ⟨9,12,false,(9447/20000)⟩, ⟨10,10,true,(22451/31250)⟩, ⟨11,7,true,(169387/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(463493/1000000)), ((31/251),(225629/500000)), ((274371/500000),(220/251)), ((217211/500000),(220/251)), ((529671/1000000),(220/251)), ((271963/500000),(220/251)), ((152221/500000),(601003/1000000)), ((43301/200000),(514461/1000000)), ((132487/500000),(110777/200000)), ((61823/125000),(156699/200000)), ((22451/31250),1), ((31/251),(557393/1000000)), ((31/251),(9447/20000)), ((741199/1000000),1)]
def cutGroup2 : List Cut := [⟨12,6,false,(601003/1000000)⟩, ⟨13,6,true,(54303/200000)⟩, ⟨14,8,true,(132487/500000)⟩, ⟨15,6,true,(28343/100000)⟩, ⟨16,9,true,(61823/125000)⟩, ⟨17,7,true,(43301/200000)⟩, ⟨18,6,true,(152221/500000)⟩, ⟨1,3,true,(217211/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(463493/1000000)), ((31/251),(220939/500000)), ((274371/500000),(220/251)), ((217211/500000),(220/251)), ((529671/1000000),(220/251)), ((109903/200000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((133029/500000),(110777/200000)), ((123917/250000),(156699/200000)), ((22451/31250),1), ((31/251),(557393/1000000)), ((31/251),(232837/500000)), ((743473/1000000),1)]
def cutGroup3 : List Cut := [⟨19,12,false,(232837/500000)⟩, ⟨12,6,false,(110777/200000)⟩, ⟨12,7,false,(116487/250000)⟩, ⟨20,8,true,(133029/500000)⟩, ⟨16,9,true,(123917/250000)⟩, ⟨18,1,false,(220939/500000)⟩, ⟨7,13,true,(743473/1000000)⟩, ⟨8,5,true,(109903/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨20,8,true,(2673/10000)⟩, ⟨16,9,true,(49691/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-71114495157/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3674345533307/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((7000489839/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7347681/126002000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-835290642099/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2797868650413/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-3963742739/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5534044800623/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-951199982579/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-986142555311/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (20928365349/31500500000)⟩, ⟨146, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (64695050166547/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (17404327410163/50200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (539902724997/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (20928365349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((20928365349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (25919126359/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25919126359/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,3,4) true (52006439033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52006439033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (64695050166547/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-64695050166547/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6665679427/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6665679427/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (66769311/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-66769311/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (22521561/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22521561/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (17404327410163/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-17404327410163/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (539902724997/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-539902724997/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [50, 46, 33], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [75, 45, 73, 49, 7], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [53, 48, 52, 49, 9], ⟨126, true, (35067/250000)⟩⟩, ⟨.polynomial 3, [53, 48, 51, 49, 10], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [73, 41, 71, 43, 19], ⟨356, true, (75523/500000)⟩⟩, ⟨.polynomial 5, [59, 45, 57, 46, 15], ⟨138, true, (25633/250000)⟩⟩, ⟨.polynomial 6, [55, 33, 54, 34, 12], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [79, 34, 64, 58, 21], ⟨129, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩, ⟨138, true, (25633/250000)⟩, ⟨356, true, (75523/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (35067/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨245, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 32, 0, 38, 11], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 9, [8, 64, 39, 79, 57, 70, 12], ⟨47, true, (3331/25000)⟩⟩, ⟨.polynomial 10, [51, 66, 39, 75, 47, 73, 21], ⟨346, true, (124327/1000000)⟩⟩, ⟨.polynomial 11, [10, 68, 45, 9, 62, 70, 15], ⟨49, true, (141899/500000)⟩⟩, ⟨.polynomial 12, [85, 49, 58, 80, 83, 51, 20], ⟨56, true, (69377/500000)⟩⟩, ⟨.polynomial 13, [77, 7, 69, 54, 76, 50, 28], ⟨468, true, (5849/50000)⟩⟩, ⟨.polynomial 14, [1, 8, 70, 53, 74, 51, 29], ⟨568, true, (67919/500000)⟩⟩, ⟨.polynomial 15, [14, 52, 61, 56, 65, 54, 23], ⟨456, true, (22413/125000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (22413/125000)⟩, ⟨568, true, (67919/500000)⟩, ⟨468, true, (5849/50000)⟩, ⟨56, true, (69377/500000)⟩, ⟨49, true, (141899/500000)⟩, ⟨346, true, (124327/1000000)⟩, ⟨47, true, (3331/25000)⟩, ⟨149, true, (97719/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [66, 52, 59, 57, 65, 53, 24], ⟨467, true, (115637/1000000)⟩⟩, ⟨.polynomial 17, [86, 45, 78, 58, 83, 51, 31], ⟨357, true, (83927/500000)⟩⟩, ⟨.polynomial 18, [61, 9, 36, 69, 14, 46, 20], ⟨279, true, (130041/1000000)⟩⟩, ⟨.polynomial 19, [93, 42, 7, 65, 17, 3, 24], ⟨56, true, (140041/1000000)⟩⟩, ⟨.polynomial 20, [94, 46, 71, 81, 92, 52, 34], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 21, [72, 39, 12, 64, 13, 4, 26], ⟨167, true, (24207/250000)⟩⟩, ⟨.polynomial 22, [73, 40, 50, 18, 71, 42, 23], ⟨127, true, (154557/1000000)⟩⟩, ⟨.polynomial 23, [13, 81, 51], ⟨14, true, (7981/25000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (7981/25000)⟩, ⟨127, true, (154557/1000000)⟩, ⟨167, true, (24207/250000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (140041/1000000)⟩, ⟨279, true, (130041/1000000)⟩, ⟨357, true, (83927/500000)⟩, ⟨467, true, (115637/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [88, 80, 10], ⟨48, true, (15149/50000)⟩⟩, ⟨.polynomial 25, [78, 22, 62], ⟨123, true, (81567/250000)⟩⟩, ⟨.polynomial 26, [76, 72, 10], ⟨245, true, (45663/125000)⟩⟩, ⟨.polynomial 27, [6, 4, 53], ⟨125, true, (23701/62500)⟩⟩, ⟨.polynomial 28, [74, 70, 13], ⟨258, true, (160919/500000)⟩⟩, ⟨.polynomial 29, [8, 10, 51], ⟨259, true, (3547/10000)⟩⟩, ⟨.polynomial 30, [58, 13, 8], ⟨146, true, (61093/200000)⟩⟩, ⟨.polynomial 31, [14, 24, 49], ⟨469, true, (77969/250000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (77969/250000)⟩, ⟨146, true, (61093/200000)⟩, ⟨259, true, (3547/10000)⟩, ⟨258, true, (160919/500000)⟩, ⟨125, true, (23701/62500)⟩, ⟨245, true, (45663/125000)⟩, ⟨123, true, (81567/250000)⟩, ⟨48, true, (15149/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [94, 32], ⟨16, true, (6411/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 22, 97, 100, 94, 15, 65], ⟨567, true, (101433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 29, 14, 101, 9, 74, 65], ⟨468, true, (25837/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [49, 63, 93, 25, 94, 65, 59], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 62, 94, 97, 110, 9, 87], ⟨247, true, (349639/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 63, 95, 98, 108, 83, 34], ⟨267, true, (4983/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [50, 2, 93, 99, 102, 22, 6], ⟨467, true, (136003/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [50, 60, 95, 6, 114, 13, 91], ⟨236, true, (12181/100000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (12181/100000)⟩, ⟨467, true, (136003/1000000)⟩, ⟨267, true, (4983/50000)⟩, ⟨247, true, (349639/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨468, true, (25837/200000)⟩, ⟨567, true, (101433/1000000)⟩, ⟨16, true, (6411/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨236, true, (12181/100000)⟩, ⟨467, true, (136003/1000000)⟩, ⟨267, true, (4983/50000)⟩, ⟨247, true, (349639/1000000)⟩, ⟨468, true, (25837/200000)⟩, ⟨567, true, (101433/1000000)⟩, ⟨146, true, (61093/200000)⟩, ⟨259, true, (3547/10000)⟩, ⟨258, true, (160919/500000)⟩, ⟨125, true, (23701/62500)⟩, ⟨245, true, (45663/125000)⟩, ⟨14, true, (7981/25000)⟩, ⟨127, true, (154557/1000000)⟩, ⟨167, true, (24207/250000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨279, true, (130041/1000000)⟩, ⟨456, true, (22413/125000)⟩, ⟨47, true, (3331/25000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (25633/250000)⟩, ⟨356, true, (75523/500000)⟩, ⟨126, true, (35067/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (64695050166547/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (539902724997/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 24, 30, 31, 32, 34, 35, 37, 38, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 64, 65, 66, 68, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 86, 88, 90, 91, 92, 95, 96, 97, 101, 102, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [30, 21, 55, 0, 70, 67, 63], ⟨67, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [30, 50, 23, 1, 9, 51, 42], ⟨568, true, (38913/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [30, 18, 57, 59, 74, 13, 66], ⟨16, true, (74281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [31, 19, 58, 60, 61, 12], ⟨126, true, (2893/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [32, 20, 59, 61, 31, 51], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [33, 21, 60, 62, 31, 49], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [33, 12, 2, 63, 65, 58, 26], ⟨368, true, (94011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [34, 50, 19, 10, 63, 25], ⟨479, true, (112617/1000000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (112617/1000000)⟩, ⟨368, true, (94011/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨126, true, (2893/20000)⟩, ⟨16, true, (74281/500000)⟩, ⟨568, true, (38913/250000)⟩, ⟨67, true, (28993/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [35, 51, 20, 11, 15, 52, 48], ⟨579, true, (120767/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [3, 47, 1, 10, 82, 80, 32], ⟨27, true, (15347/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 48, 2, 11, 21, 7, 72], ⟨17, true, (136489/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 49, 3, 12, 69, 7, 30], ⟨127, true, (24267/125000)⟩⟩, ⟨.polynomial 33, [80, 11, 60], ⟨37, true, (75493/250000)⟩⟩, ⟨.polynomial 34, [30, 2, 56], ⟨14, true, (362729/1000000)⟩⟩, ⟨.polynomial 35, [79, 75, 18], ⟨48, true, (63037/200000)⟩⟩, ⟨.polynomial 36, [32, 75, 7], ⟨49, true, (338857/1000000)⟩⟩]
def state6 : List Endpoint := [⟨49, true, (338857/1000000)⟩, ⟨48, true, (63037/200000)⟩, ⟨14, true, (362729/1000000)⟩, ⟨37, true, (75493/250000)⟩, ⟨127, true, (24267/125000)⟩, ⟨17, true, (136489/1000000)⟩, ⟨27, true, (15347/125000)⟩, ⟨579, true, (120767/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [16, 71, 37], ⟨235, true, (11433/31250)⟩⟩, ⟨.polynomial 38, [17, 13, 66], ⟨123, true, (17973/50000)⟩⟩, ⟨.polynomial 39, [32, 6, 60], ⟨125, true, (83759/200000)⟩⟩, ⟨.polynomial 40, [74, 73, 17], ⟨258, true, (85413/250000)⟩⟩, ⟨.polynomial 41, [34, 35, 11], ⟨259, true, (382467/1000000)⟩⟩, ⟨.polynomial 42, [64, 22, 34], ⟨146, true, (325831/1000000)⟩⟩, ⟨.polynomial 43, [27, 13, 60], ⟨569, true, (197/625)⟩⟩, ⟨.polynomial 1, [96, 42, 95, 79, 50], ⟨29, true, (1634/15625)⟩⟩]
def state7 : List Endpoint := [⟨29, true, (1634/15625)⟩, ⟨569, true, (197/625)⟩, ⟨146, true, (325831/1000000)⟩, ⟨259, true, (382467/1000000)⟩, ⟨258, true, (85413/250000)⟩, ⟨125, true, (83759/200000)⟩, ⟨123, true, (17973/50000)⟩, ⟨235, true, (11433/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 2, [82, 79, 81, 5, 52], ⟨126, true, (29997/200000)⟩⟩, ⟨.polynomial 3, [82, 4, 81, 80, 53], ⟨269, true, (145089/1000000)⟩⟩, ⟨.polynomial 5, [8, 78, 85, 79, 57], ⟨138, true, (113869/1000000)⟩⟩, ⟨.polynomial 7, [99, 45, 89, 85, 61], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 8, [84, 68, 0, 72, 52], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 44, [39, 18, 76, 19, 87, 92, 54], ⟨47, true, (31493/200000)⟩⟩, ⟨.polynomial 10, [83, 91, 8, 96, 79, 15, 62], ⟨346, true, (6729/50000)⟩⟩, ⟨.polynomial 45, [80, 11, 24, 12, 4, 86, 61], ⟨168, true, (108547/1000000)⟩⟩]
def state8 : List Endpoint := [⟨168, true, (108547/1000000)⟩, ⟨346, true, (6729/50000)⟩, ⟨47, true, (31493/200000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨138, true, (113869/1000000)⟩, ⟨269, true, (145089/1000000)⟩, ⟨126, true, (29997/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [42, 81, 87, 85, 89, 83, 61], ⟨456, true, (94831/500000)⟩⟩, ⟨.polynomial 17, [102, 76, 96, 86, 20, 80, 67], ⟨357, true, (85811/500000)⟩⟩, ⟨.polynomial 18, [36, 5, 72, 92, 8, 77, 29], ⟨279, true, (14077/100000)⟩⟩, ⟨.polynomial 19, [108, 12, 19, 90, 11, 2, 61], ⟨56, true, (31783/200000)⟩⟩, ⟨.polynomial 46, [46, 75, 80, 24, 15, 79, 62], ⟨157, true, (4997/50000)⟩⟩, ⟨.polynomial 21, [95, 75, 8, 39, 9, 38, 63], ⟨167, true, (12491/125000)⟩⟩, ⟨.polynomial 47, [111, 77, 24, 3, 110, 30, 65], ⟨79, true, (3119/31250)⟩⟩, ⟨.polynomial 23, [9, 28, 82], ⟨14, true, (193477/500000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (193477/500000)⟩, ⟨79, true, (3119/31250)⟩, ⟨167, true, (12491/125000)⟩, ⟨157, true, (4997/50000)⟩, ⟨56, true, (31783/200000)⟩, ⟨279, true, (14077/100000)⟩, ⟨357, true, (85811/500000)⟩, ⟨456, true, (94831/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨14, true, (193477/500000)⟩, ⟨79, true, (3119/31250)⟩, ⟨167, true, (12491/125000)⟩, ⟨157, true, (4997/50000)⟩, ⟨56, true, (31783/200000)⟩, ⟨279, true, (14077/100000)⟩, ⟨357, true, (85811/500000)⟩, ⟨456, true, (94831/500000)⟩, ⟨168, true, (108547/1000000)⟩, ⟨346, true, (6729/50000)⟩, ⟨47, true, (31493/200000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨138, true, (113869/1000000)⟩, ⟨126, true, (29997/200000)⟩, ⟨29, true, (1634/15625)⟩, ⟨569, true, (197/625)⟩, ⟨235, true, (11433/31250)⟩, ⟨48, true, (63037/200000)⟩, ⟨37, true, (75493/250000)⟩, ⟨127, true, (24267/125000)⟩, ⟨17, true, (136489/1000000)⟩, ⟨27, true, (15347/125000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨16, true, (74281/500000)⟩, ⟨568, true, (38913/250000)⟩, ⟨236, true, (12181/100000)⟩, ⟨467, true, (136003/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨356, true, (75523/500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (64695050166547/251000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (539902724997/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 23, 25, 27, 28, 29, 30, 34, 35, 37, 38, 40, 41, 54, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 114] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [68, 21, 3], ⟨15, true, (329429/1000000)⟩⟩, ⟨.polynomial 49, [5, 67, 27], ⟨58, true, (407567/1000000)⟩⟩, ⟨.polynomial 25, [29, 16, 57], ⟨123, true, (72959/200000)⟩⟩, ⟨.polynomial 26, [66, 64, 10], ⟨245, true, (187831/500000)⟩⟩, ⟨.polynomial 27, [33, 24, 7], ⟨125, true, (85147/200000)⟩⟩, ⟨.polynomial 30, [54, 33, 7], ⟨146, true, (328931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 15, 75, 77, 74, 12, 58], ⟨567, true, (101857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 37, 11, 78, 25, 65, 58], ⟨468, true, (131289/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (131289/1000000)⟩, ⟨567, true, (101857/1000000)⟩, ⟨146, true, (328931/1000000)⟩, ⟨125, true, (85147/200000)⟩, ⟨245, true, (187831/500000)⟩, ⟨123, true, (72959/200000)⟩, ⟨58, true, (407567/1000000)⟩, ⟨15, true, (329429/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [50, 63, 33, 79, 6, 64, 56], ⟨568, true, (160541/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 12, 30, 77, 84, 5, 73], ⟨247, true, (89367/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 13, 31, 78, 83, 71, 24], ⟨267, true, (101029/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 14, 32, 79, 80, 18, 5], ⟨467, true, (29247/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 20, 78, 37, 88, 9, 77], ⟨236, true, (15821/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [50, 43, 74, 0, 35, 32, 81], ⟨67, true, (62391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [50, 69, 28, 1, 31, 71], ⟨356, true, (153581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [50, 22, 76, 78, 89, 15, 14], ⟨16, true, (82243/500000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (82243/500000)⟩, ⟨356, true, (153581/1000000)⟩, ⟨67, true, (62391/500000)⟩, ⟨236, true, (15821/125000)⟩, ⟨467, true, (29247/200000)⟩, ⟨267, true, (101029/1000000)⟩, ⟨247, true, (89367/250000)⟩, ⟨568, true, (160541/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [51, 23, 77, 79, 80, 11], ⟨126, true, (3773/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 11, 0, 80, 82, 75, 30], ⟨368, true, (47607/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 67, 38, 8, 80, 29], ⟨479, true, (113519/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [43, 21, 7, 68, 69, 66, 35], ⟨579, true, (63069/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [43, 65, 1, 8, 95, 93, 35], ⟨27, true, (24651/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [44, 66, 2, 9, 21, 5, 88], ⟨17, true, (149481/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [45, 67, 3, 10, 86, 5, 34], ⟨127, true, (19573/100000)⟩⟩, ⟨.polynomial 33, [94, 9, 77], ⟨37, true, (155391/500000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (155391/500000)⟩, ⟨127, true, (19573/100000)⟩, ⟨17, true, (149481/1000000)⟩, ⟨27, true, (24651/200000)⟩, ⟨579, true, (63069/500000)⟩, ⟨479, true, (113519/1000000)⟩, ⟨368, true, (47607/500000)⟩, ⟨126, true, (3773/25000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [34, 2, 73], ⟨14, true, (199973/500000)⟩⟩, ⟨.polynomial 35, [94, 91, 17], ⟨48, true, (317289/1000000)⟩⟩, ⟨.polynomial 36, [36, 27, 7], ⟨49, true, (46349/125000)⟩⟩, ⟨.polynomial 50, [31, 93, 18], ⟨58, true, (51557/125000)⟩⟩, ⟨.polynomial 37, [15, 89, 13], ⟨235, true, (373149/1000000)⟩⟩, ⟨.polynomial 38, [16, 12, 84], ⟨123, true, (46311/125000)⟩⟩, ⟨.polynomial 39, [59, 7, 33], ⟨125, true, (427329/1000000)⟩⟩, ⟨.polynomial 40, [92, 91, 22], ⟨258, true, (346541/1000000)⟩⟩]
def state13 : List Endpoint := [⟨258, true, (346541/1000000)⟩, ⟨125, true, (427329/1000000)⟩, ⟨123, true, (46311/125000)⟩, ⟨235, true, (373149/1000000)⟩, ⟨58, true, (51557/125000)⟩, ⟨49, true, (46349/125000)⟩, ⟨48, true, (317289/1000000)⟩, ⟨14, true, (199973/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨258, true, (346541/1000000)⟩, ⟨125, true, (427329/1000000)⟩, ⟨123, true, (46311/125000)⟩, ⟨235, true, (373149/1000000)⟩, ⟨58, true, (51557/125000)⟩, ⟨49, true, (46349/125000)⟩, ⟨48, true, (317289/1000000)⟩, ⟨14, true, (199973/500000)⟩, ⟨37, true, (155391/500000)⟩, ⟨127, true, (19573/100000)⟩, ⟨17, true, (149481/1000000)⟩, ⟨27, true, (24651/200000)⟩, ⟨579, true, (63069/500000)⟩, ⟨479, true, (113519/1000000)⟩, ⟨368, true, (47607/500000)⟩, ⟨16, true, (82243/500000)⟩, ⟨236, true, (15821/125000)⟩, ⟨467, true, (29247/200000)⟩, ⟨267, true, (101029/1000000)⟩, ⟨567, true, (101857/1000000)⟩, ⟨245, true, (187831/500000)⟩, ⟨167, true, (12491/125000)⟩, ⟨157, true, (4997/50000)⟩, ⟨56, true, (31783/200000)⟩, ⟨279, true, (14077/100000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (64695050166547/251000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (539902724997/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 25, 28, 34, 35, 36, 37, 43, 44, 55, 56, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [29, 24, 12], ⟨259, true, (398567/1000000)⟩⟩, ⟨.polynomial 42, [49, 18, 22], ⟨146, true, (339163/1000000)⟩⟩, ⟨.polynomial 43, [21, 14, 46], ⟨569, true, (64199/200000)⟩⟩, ⟨.polynomial 1, [77, 29, 76, 64, 36], ⟨29, true, (52381/500000)⟩⟩, ⟨.polynomial 2, [67, 64, 66, 5, 38], ⟨126, true, (30227/200000)⟩⟩, ⟨.polynomial 3, [67, 4, 66, 65, 39], ⟨269, true, (147259/1000000)⟩⟩, ⟨.polynomial 5, [8, 63, 70, 64, 43], ⟨138, true, (115423/1000000)⟩⟩, ⟨.polynomial 51, [10, 61, 23, 63, 42], ⟨356, true, (154609/1000000)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (154609/1000000)⟩, ⟨138, true, (115423/1000000)⟩, ⟨269, true, (147259/1000000)⟩, ⟨126, true, (30227/200000)⟩, ⟨29, true, (52381/500000)⟩, ⟨569, true, (64199/200000)⟩, ⟨146, true, (339163/1000000)⟩, ⟨259, true, (398567/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [81, 33, 74, 71, 48], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 8, [70, 55, 0, 58, 39], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 44, [30, 20, 62, 21, 73, 77, 41], ⟨47, true, (165187/1000000)⟩⟩, ⟨.polynomial 10, [69, 76, 9, 80, 65, 17, 49], ⟨346, true, (136487/1000000)⟩⟩, ⟨.polynomial 45, [66, 12, 26, 13, 5, 72, 48], ⟨168, true, (111091/1000000)⟩⟩, ⟨.polynomial 14, [36, 6, 78, 69, 17, 67, 54], ⟨568, true, (2011/12500)⟩⟩, ⟨.polynomial 15, [34, 68, 74, 72, 76, 70, 49], ⟨456, true, (191121/1000000)⟩⟩, ⟨.polynomial 17, [86, 63, 82, 73, 23, 67, 55], ⟨357, true, (173067/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (173067/1000000)⟩, ⟨456, true, (191121/1000000)⟩, ⟨568, true, (2011/12500)⟩, ⟨168, true, (111091/1000000)⟩, ⟨346, true, (136487/1000000)⟩, ⟨47, true, (165187/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 18, [34, 6, 60, 79, 10, 64, 44], ⟨279, true, (141309/1000000)⟩⟩, ⟨.polynomial 19, [91, 14, 22, 77, 13, 2, 49], ⟨56, true, (164363/1000000)⟩⟩, ⟨.polynomial 20, [92, 40, 81, 85, 91, 69, 58], ⟨257, true, (13423/100000)⟩⟩, ⟨.polynomial 46, [39, 64, 68, 28, 18, 67, 51], ⟨157, true, (102917/1000000)⟩⟩, ⟨.polynomial 21, [83, 64, 10, 38, 11, 37, 52], ⟨167, true, (12653/125000)⟩⟩, ⟨.polynomial 47, [95, 66, 28, 4, 94, 34, 54], ⟨79, true, (106127/1000000)⟩⟩, ⟨.polynomial 23, [11, 32, 70], ⟨14, true, (101917/250000)⟩⟩, ⟨.polynomial 48, [90, 33, 3], ⟨15, true, (172699/500000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (172699/500000)⟩, ⟨14, true, (101917/250000)⟩, ⟨79, true, (106127/1000000)⟩, ⟨167, true, (12653/125000)⟩, ⟨157, true, (102917/1000000)⟩, ⟨257, true, (13423/100000)⟩, ⟨56, true, (164363/1000000)⟩, ⟨279, true, (141309/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [6, 89, 10], ⟨58, true, (418243/1000000)⟩⟩, ⟨.polynomial 52, [41, 85, 17], ⟨235, true, (374177/1000000)⟩⟩, ⟨.polynomial 25, [42, 21, 80], ⟨123, true, (370703/1000000)⟩⟩, ⟨.polynomial 26, [89, 87, 12], ⟨245, true, (377121/1000000)⟩⟩, ⟨.polynomial 27, [9, 37, 8], ⟨125, true, (432877/1000000)⟩⟩, ⟨.polynomial 30, [77, 46, 8], ⟨146, true, (340459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 18, 98, 100, 97, 14, 81], ⟨567, true, (5101/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 23, 13, 101, 37, 88, 81], ⟨468, true, (132563/1000000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (132563/1000000)⟩, ⟨567, true, (5101/50000)⟩, ⟨146, true, (340459/1000000)⟩, ⟨125, true, (432877/1000000)⟩, ⟨245, true, (377121/1000000)⟩, ⟨123, true, (370703/1000000)⟩, ⟨235, true, (374177/1000000)⟩, ⟨58, true, (418243/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [73, 86, 47, 102, 7, 87, 79], ⟨568, true, (32409/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 13, 43, 100, 107, 5, 96], ⟨247, true, (359701/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 14, 44, 101, 106, 94, 29], ⟨267, true, (101191/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 15, 45, 102, 103, 20, 5], ⟨467, true, (150093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 23, 101, 51, 111, 9, 100], ⟨236, true, (63649/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [73, 29, 97, 0, 48, 45, 104], ⟨67, true, (126109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [73, 92, 33, 1, 12, 94], ⟨356, true, (77671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [73, 24, 99, 101, 112, 16, 15], ⟨16, true, (16943/100000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (16943/100000)⟩, ⟨356, true, (77671/500000)⟩, ⟨67, true, (126109/1000000)⟩, ⟨236, true, (63649/500000)⟩, ⟨467, true, (150093/1000000)⟩, ⟨267, true, (101191/1000000)⟩, ⟨247, true, (359701/1000000)⟩, ⟨568, true, (32409/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨16, true, (16943/100000)⟩, ⟨356, true, (77671/500000)⟩, ⟨67, true, (126109/1000000)⟩, ⟨236, true, (63649/500000)⟩, ⟨467, true, (150093/1000000)⟩, ⟨267, true, (101191/1000000)⟩, ⟨247, true, (359701/1000000)⟩, ⟨568, true, (32409/200000)⟩, ⟨468, true, (132563/1000000)⟩, ⟨567, true, (5101/50000)⟩, ⟨146, true, (340459/1000000)⟩, ⟨125, true, (432877/1000000)⟩, ⟨245, true, (377121/1000000)⟩, ⟨14, true, (101917/250000)⟩, ⟨79, true, (106127/1000000)⟩, ⟨167, true, (12653/125000)⟩, ⟨157, true, (102917/1000000)⟩, ⟨257, true, (13423/100000)⟩, ⟨56, true, (164363/1000000)⟩, ⟨279, true, (141309/1000000)⟩, ⟨456, true, (191121/1000000)⟩, ⟨47, true, (165187/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨138, true, (115423/1000000)⟩, ⟨29, true, (52381/500000)⟩, ⟨569, true, (64199/200000)⟩, ⟨127, true, (19573/100000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (539902724997/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22, 23, 25, 29, 30, 31, 33, 36, 37, 49, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [33, 20, 57, 59, 60, 11], ⟨126, true, (151883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [33, 11, 0, 60, 62, 55, 25], ⟨368, true, (95379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [34, 48, 29, 8, 60, 24], ⟨479, true, (113769/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 18, 7, 49, 50, 48, 29], ⟨579, true, (127003/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [32, 47, 1, 8, 75, 73, 29], ⟨27, true, (12337/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [33, 48, 2, 9, 18, 5, 68], ⟨17, true, (6139/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [34, 49, 3, 10, 66, 5, 29], ⟨127, true, (48983/250000)⟩⟩, ⟨.polynomial 33, [74, 9, 58], ⟨37, true, (312109/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (312109/1000000)⟩, ⟨127, true, (48983/250000)⟩, ⟨17, true, (6139/40000)⟩, ⟨27, true, (12337/100000)⟩, ⟨579, true, (127003/1000000)⟩, ⟨479, true, (113769/1000000)⟩, ⟨368, true, (95379/1000000)⟩, ⟨126, true, (151883/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [29, 2, 54], ⟨14, true, (205831/500000)⟩⟩, ⟨.polynomial 35, [74, 71, 17], ⟨48, true, (318563/1000000)⟩⟩, ⟨.polynomial 36, [31, 24, 7], ⟨49, true, (385083/1000000)⟩⟩, ⟨.polynomial 50, [29, 73, 18], ⟨58, true, (26213/62500)⟩⟩, ⟨.polynomial 37, [15, 69, 13], ⟨235, true, (9391/25000)⟩⟩, ⟨.polynomial 38, [16, 12, 65], ⟨123, true, (372181/1000000)⟩⟩, ⟨.polynomial 39, [31, 7, 30], ⟨125, true, (433079/1000000)⟩⟩, ⟨.polynomial 40, [72, 71, 22], ⟨258, true, (69609/200000)⟩⟩]
def state20 : List Endpoint := [⟨258, true, (69609/200000)⟩, ⟨125, true, (433079/1000000)⟩, ⟨123, true, (372181/1000000)⟩, ⟨235, true, (9391/25000)⟩, ⟨58, true, (26213/62500)⟩, ⟨49, true, (385083/1000000)⟩, ⟨48, true, (318563/1000000)⟩, ⟨14, true, (205831/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 41, [33, 35, 12], ⟨259, true, (201271/500000)⟩⟩, ⟨.polynomial 42, [63, 21, 32], ⟨146, true, (344317/1000000)⟩⟩, ⟨.polynomial 43, [27, 14, 61], ⟨569, true, (322023/1000000)⟩⟩, ⟨.polynomial 1, [90, 42, 89, 77, 51], ⟨29, true, (20953/200000)⟩⟩, ⟨.polynomial 2, [80, 77, 79, 5, 53], ⟨126, true, (15191/100000)⟩⟩, ⟨.polynomial 3, [80, 4, 79, 78, 54], ⟨269, true, (73897/500000)⟩⟩, ⟨.polynomial 5, [8, 76, 83, 77, 58], ⟨138, true, (57831/500000)⟩⟩, ⟨.polynomial 51, [10, 75, 26, 76, 57], ⟨356, true, (38887/250000)⟩⟩]
def state21 : List Endpoint := [⟨356, true, (38887/250000)⟩, ⟨138, true, (57831/500000)⟩, ⟨269, true, (73897/500000)⟩, ⟨126, true, (15191/100000)⟩, ⟨29, true, (20953/200000)⟩, ⟨569, true, (322023/1000000)⟩, ⟨146, true, (344317/1000000)⟩, ⟨259, true, (201271/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [36, 18, 74, 19, 84, 88, 54], ⟨47, true, (1673/10000)⟩⟩, ⟨.polynomial 10, [80, 87, 7, 91, 77, 15, 62], ⟨346, true, (137281/1000000)⟩⟩, ⟨.polynomial 45, [78, 10, 24, 11, 3, 83, 61], ⟨168, true, (1752/15625)⟩⟩, ⟨.polynomial 14, [45, 4, 89, 80, 15, 79, 67], ⟨568, true, (20359/125000)⟩⟩, ⟨.polynomial 15, [40, 80, 85, 83, 87, 81, 62], ⟨456, true, (191327/1000000)⟩⟩, ⟨.polynomial 17, [97, 75, 93, 84, 21, 79, 68], ⟨357, true, (43321/250000)⟩⟩, ⟨.polynomial 18, [35, 52, 73, 90, 8, 76, 59], ⟨279, true, (70707/500000)⟩⟩, ⟨.polynomial 19, [102, 12, 20, 88, 11, 2, 62], ⟨56, true, (20779/125000)⟩⟩]
def state22 : List Endpoint := [⟨56, true, (20779/125000)⟩, ⟨279, true, (70707/500000)⟩, ⟨357, true, (43321/250000)⟩, ⟨456, true, (191327/1000000)⟩, ⟨568, true, (20359/125000)⟩, ⟨168, true, (1752/15625)⟩, ⟨346, true, (137281/1000000)⟩, ⟨47, true, (1673/10000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [103, 48, 92, 96, 102, 81, 71], ⟨257, true, (135333/1000000)⟩⟩, ⟨.polynomial 46, [45, 77, 80, 26, 16, 79, 64], ⟨157, true, (20703/200000)⟩⟩, ⟨.polynomial 21, [94, 77, 56, 39, 57, 38, 65], ⟨167, true, (12709/125000)⟩⟩, ⟨.polynomial 47, [106, 79, 26, 4, 105, 32, 67], ⟨79, true, (27023/250000)⟩⟩, ⟨.polynomial 23, [11, 30, 82], ⟨14, true, (16551/40000)⟩⟩, ⟨.polynomial 48, [101, 31, 3], ⟨15, true, (34999/100000)⟩⟩, ⟨.polynomial 49, [6, 100, 10], ⟨58, true, (52763/125000)⟩⟩, ⟨.polynomial 25, [42, 18, 91], ⟨123, true, (23263/62500)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (23263/62500)⟩, ⟨58, true, (52763/125000)⟩, ⟨15, true, (34999/100000)⟩, ⟨14, true, (16551/40000)⟩, ⟨79, true, (27023/250000)⟩, ⟨167, true, (12709/125000)⟩, ⟨157, true, (20703/200000)⟩, ⟨257, true, (135333/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨123, true, (23263/62500)⟩, ⟨58, true, (52763/125000)⟩, ⟨15, true, (34999/100000)⟩, ⟨14, true, (16551/40000)⟩, ⟨79, true, (27023/250000)⟩, ⟨167, true, (12709/125000)⟩, ⟨157, true, (20703/200000)⟩, ⟨257, true, (135333/1000000)⟩, ⟨56, true, (20779/125000)⟩, ⟨279, true, (70707/500000)⟩, ⟨357, true, (43321/250000)⟩, ⟨456, true, (191327/1000000)⟩, ⟨568, true, (20359/125000)⟩, ⟨168, true, (1752/15625)⟩, ⟨346, true, (137281/1000000)⟩, ⟨47, true, (1673/10000)⟩, ⟨356, true, (38887/250000)⟩, ⟨138, true, (57831/500000)⟩, ⟨126, true, (15191/100000)⟩, ⟨29, true, (20953/200000)⟩, ⟨569, true, (322023/1000000)⟩, ⟨48, true, (318563/1000000)⟩, ⟨37, true, (312109/1000000)⟩, ⟨127, true, (48983/250000)⟩, ⟨17, true, (6139/40000)⟩, ⟨27, true, (12337/100000)⟩, ⟨16, true, (16943/100000)⟩, ⟨467, true, (150093/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (539902724997/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 30, 32, 33, 34, 35, 40, 44, 62, 63, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 26, [61, 59, 11], ⟨245, true, (377327/1000000)⟩⟩, ⟨.polynomial 27, [8, 24, 7], ⟨125, true, (21739/50000)⟩⟩, ⟨.polynomial 28, [61, 60, 14], ⟨258, true, (43609/125000)⟩⟩, ⟨.polynomial 30, [51, 30, 8], ⟨146, true, (68953/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [48, 18, 71, 73, 70, 14, 55], ⟨567, true, (25511/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 21, 13, 74, 26, 61, 55], ⟨468, true, (133029/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [46, 12, 30, 72, 79, 5, 68], ⟨247, true, (360343/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 13, 31, 73, 78, 66, 25], ⟨267, true, (101301/1000000)⟩⟩]
def state24 : List Endpoint := [⟨267, true, (101301/1000000)⟩, ⟨247, true, (360343/1000000)⟩, ⟨468, true, (133029/1000000)⟩, ⟨567, true, (25511/250000)⟩, ⟨146, true, (68953/200000)⟩, ⟨258, true, (43609/125000)⟩, ⟨125, true, (21739/50000)⟩, ⟨245, true, (377327/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 14, 32, 74, 75, 19, 4], ⟨467, true, (151341/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [48, 22, 73, 35, 83, 9, 72], ⟨236, true, (31871/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [47, 26, 69, 0, 35, 32, 76], ⟨67, true, (25267/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [46, 22, 70, 72, 83, 14, 13], ⟨16, true, (21359/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [47, 23, 71, 73, 74, 10], ⟨126, true, (152139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 9, 0, 74, 76, 69, 30], ⟨368, true, (23851/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [48, 62, 37, 7, 74, 42], ⟨479, true, (1423/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [46, 20, 6, 63, 64, 62, 35], ⟨579, true, (31789/250000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (31789/250000)⟩, ⟨479, true, (1423/12500)⟩, ⟨368, true, (23851/250000)⟩, ⟨126, true, (152139/1000000)⟩, ⟨16, true, (21359/125000)⟩, ⟨67, true, (25267/200000)⟩, ⟨236, true, (31871/250000)⟩, ⟨467, true, (151341/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [46, 61, 1, 7, 89, 87, 35], ⟨27, true, (61697/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [47, 62, 2, 8, 20, 5, 82], ⟨17, true, (3093/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [48, 63, 3, 9, 80, 5, 47], ⟨127, true, (12249/62500)⟩⟩, ⟨.polynomial 33, [88, 8, 72], ⟨37, true, (62467/200000)⟩⟩, ⟨.polynomial 34, [35, 2, 68], ⟨14, true, (8299/20000)⟩⟩, ⟨.polynomial 35, [88, 85, 15], ⟨48, true, (319029/1000000)⟩⟩, ⟨.polynomial 36, [37, 26, 7], ⟨49, true, (24327/62500)⟩⟩, ⟨.polynomial 38, [13, 10, 77], ⟨123, true, (372623/1000000)⟩⟩]
def state26 : List Endpoint := [⟨123, true, (372623/1000000)⟩, ⟨49, true, (24327/62500)⟩, ⟨48, true, (319029/1000000)⟩, ⟨14, true, (8299/20000)⟩, ⟨37, true, (62467/200000)⟩, ⟨127, true, (12249/62500)⟩, ⟨17, true, (3093/20000)⟩, ⟨27, true, (61697/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 39, [31, 5, 30], ⟨125, true, (27177/62500)⟩⟩, ⟨.polynomial 41, [32, 34, 9], ⟨259, true, (403903/1000000)⟩⟩, ⟨.polynomial 42, [74, 17, 31], ⟨146, true, (346013/1000000)⟩⟩, ⟨.polynomial 53, [33, 22, 32], ⟨156, true, (307231/1000000)⟩⟩, ⟨.polynomial 43, [23, 12, 73], ⟨569, true, (1611/5000)⟩⟩, ⟨.polynomial 2, [91, 88, 90, 4, 64], ⟨126, true, (76073/500000)⟩⟩, ⟨.polynomial 3, [91, 4, 90, 89, 65], ⟨269, true, (73989/500000)⟩⟩, ⟨.polynomial 5, [7, 87, 94, 88, 69], ⟨138, true, (28931/250000)⟩⟩]
def state27 : List Endpoint := [⟨138, true, (28931/250000)⟩, ⟨269, true, (73989/500000)⟩, ⟨126, true, (76073/500000)⟩, ⟨569, true, (1611/5000)⟩, ⟨156, true, (307231/1000000)⟩, ⟨146, true, (346013/1000000)⟩, ⟨259, true, (403903/1000000)⟩, ⟨125, true, (27177/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨138, true, (28931/250000)⟩, ⟨269, true, (73989/500000)⟩, ⟨126, true, (76073/500000)⟩, ⟨569, true, (1611/5000)⟩, ⟨156, true, (307231/1000000)⟩, ⟨146, true, (346013/1000000)⟩, ⟨259, true, (403903/1000000)⟩, ⟨125, true, (27177/62500)⟩, ⟨49, true, (24327/62500)⟩, ⟨48, true, (319029/1000000)⟩, ⟨14, true, (8299/20000)⟩, ⟨37, true, (62467/200000)⟩, ⟨127, true, (12249/62500)⟩, ⟨17, true, (3093/20000)⟩, ⟨27, true, (61697/500000)⟩, ⟨479, true, (1423/12500)⟩, ⟨368, true, (23851/250000)⟩, ⟨16, true, (21359/125000)⟩, ⟨236, true, (31871/250000)⟩, ⟨467, true, (151341/1000000)⟩, ⟨267, true, (101301/1000000)⟩, ⟨258, true, (43609/125000)⟩, ⟨245, true, (377327/1000000)⟩, ⟨58, true, (52763/125000)⟩, ⟨157, true, (20703/200000)⟩, ⟨56, true, (20779/125000)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (539902724997/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 29, 31, 33, 38, 40, 51, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [22, 13, 51, 14, 61, 65, 31], ⟨47, true, (167881/1000000)⟩⟩, ⟨.polynomial 10, [57, 64, 6, 68, 54, 10, 39], ⟨346, true, (34387/250000)⟩⟩, ⟨.polynomial 54, [56, 65, 6, 69, 55, 25, 40], ⟨356, true, (38947/250000)⟩⟩, ⟨.polynomial 45, [56, 24, 19, 10, 3, 61, 39], ⟨168, true, (56237/500000)⟩⟩, ⟨.polynomial 14, [29, 4, 67, 58, 27, 57, 45], ⟨568, true, (32719/200000)⟩⟩, ⟨.polynomial 15, [27, 58, 63, 61, 65, 59, 40], ⟨456, true, (47839/250000)⟩⟩, ⟨.polynomial 17, [75, 53, 71, 62, 17, 57, 46], ⟨357, true, (86661/500000)⟩⟩, ⟨.polynomial 18, [27, 34, 51, 68, 8, 54, 37], ⟨279, true, (70729/500000)⟩⟩]
def state28 : List Endpoint := [⟨279, true, (70729/500000)⟩, ⟨357, true, (86661/500000)⟩, ⟨456, true, (47839/250000)⟩, ⟨568, true, (32719/200000)⟩, ⟨168, true, (56237/500000)⟩, ⟨356, true, (38947/250000)⟩, ⟨346, true, (34387/250000)⟩, ⟨47, true, (167881/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [80, 11, 16, 66, 34, 2, 40], ⟨56, true, (41683/250000)⟩⟩, ⟨.polynomial 20, [81, 33, 70, 74, 80, 59, 49], ⟨257, true, (27111/200000)⟩⟩, ⟨.polynomial 46, [32, 55, 58, 22, 16, 57, 42], ⟨157, true, (51843/500000)⟩⟩, ⟨.polynomial 21, [72, 55, 38, 31, 39, 30, 43], ⟨167, true, (1591/15625)⟩⟩, ⟨.polynomial 47, [84, 57, 22, 4, 83, 27, 45], ⟨79, true, (108651/1000000)⟩⟩, ⟨.polynomial 23, [12, 26, 60], ⟨14, true, (415531/1000000)⟩⟩, ⟨.polynomial 48, [79, 27, 3], ⟨15, true, (43917/125000)⟩⟩, ⟨.polynomial 49, [6, 78, 10], ⟨58, true, (423327/1000000)⟩⟩]
def state29 : List Endpoint := [⟨58, true, (423327/1000000)⟩, ⟨15, true, (43917/125000)⟩, ⟨14, true, (415531/1000000)⟩, ⟨79, true, (108651/1000000)⟩, ⟨167, true, (1591/15625)⟩, ⟨157, true, (51843/500000)⟩, ⟨257, true, (27111/200000)⟩, ⟨56, true, (41683/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 25, [34, 18, 69], ⟨123, true, (37263/100000)⟩⟩, ⟨.polynomial 26, [77, 75, 11], ⟨245, true, (94339/250000)⟩⟩, ⟨.polynomial 27, [8, 30, 7], ⟨125, true, (17409/40000)⟩⟩, ⟨.polynomial 28, [77, 76, 14], ⟨258, true, (69919/200000)⟩⟩, ⟨.polynomial 30, [67, 39, 8], ⟨146, true, (69233/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [64, 19, 87, 89, 86, 14, 71], ⟨567, true, (102049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 19, 13, 90, 31, 77, 71], ⟨468, true, (66587/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 12, 36, 88, 95, 5, 84], ⟨247, true, (14421/40000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (14421/40000)⟩, ⟨468, true, (66587/500000)⟩, ⟨567, true, (102049/1000000)⟩, ⟨146, true, (69233/200000)⟩, ⟨258, true, (69919/200000)⟩, ⟨125, true, (17409/40000)⟩, ⟨245, true, (94339/250000)⟩, ⟨123, true, (37263/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 13, 37, 89, 94, 82, 26], ⟨267, true, (50667/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 14, 38, 90, 91, 19, 4], ⟨467, true, (3793/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 22, 89, 43, 99, 9, 88], ⟨236, true, (7971/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [63, 24, 85, 0, 41, 38, 92], ⟨67, true, (126377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [62, 22, 86, 88, 99, 14, 13], ⟨16, true, (17129/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [63, 23, 87, 89, 90, 10], ⟨126, true, (152199/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 9, 0, 90, 92, 85, 30], ⟨368, true, (95411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [64, 78, 43, 7, 90, 58], ⟨479, true, (5693/50000)⟩⟩]
def state31 : List Endpoint := [⟨479, true, (5693/50000)⟩, ⟨368, true, (95411/1000000)⟩, ⟨126, true, (152199/1000000)⟩, ⟨16, true, (17129/100000)⟩, ⟨67, true, (126377/1000000)⟩, ⟨236, true, (7971/62500)⟩, ⟨467, true, (3793/25000)⟩, ⟨267, true, (50667/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨479, true, (5693/50000)⟩, ⟨368, true, (95411/1000000)⟩, ⟨126, true, (152199/1000000)⟩, ⟨16, true, (17129/100000)⟩, ⟨67, true, (126377/1000000)⟩, ⟨236, true, (7971/62500)⟩, ⟨467, true, (3793/25000)⟩, ⟨267, true, (50667/500000)⟩, ⟨468, true, (66587/500000)⟩, ⟨567, true, (102049/1000000)⟩, ⟨258, true, (69919/200000)⟩, ⟨245, true, (94339/250000)⟩, ⟨58, true, (423327/1000000)⟩, ⟨14, true, (415531/1000000)⟩, ⟨79, true, (108651/1000000)⟩, ⟨167, true, (1591/15625)⟩, ⟨157, true, (51843/500000)⟩, ⟨257, true, (27111/200000)⟩, ⟨56, true, (41683/250000)⟩, ⟨279, true, (70729/500000)⟩, ⟨47, true, (167881/1000000)⟩, ⟨569, true, (1611/5000)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (539902724997/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 31, 35, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 15, 6, 43, 44, 42, 21], ⟨579, true, (63591/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [26, 41, 1, 7, 69, 67, 23], ⟨27, true, (61701/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [27, 42, 2, 8, 15, 5, 62], ⟨17, true, (38747/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [28, 43, 3, 9, 60, 5, 27], ⟨127, true, (195997/1000000)⟩⟩, ⟨.polynomial 33, [68, 8, 52], ⟨37, true, (312377/1000000)⟩⟩, ⟨.polynomial 34, [25, 2, 48], ⟨14, true, (415869/1000000)⟩⟩, ⟨.polynomial 35, [68, 65, 14], ⟨48, true, (159587/500000)⟩⟩, ⟨.polynomial 36, [27, 21, 7], ⟨49, true, (48799/125000)⟩⟩]
def state32 : List Endpoint := [⟨49, true, (48799/125000)⟩, ⟨48, true, (159587/500000)⟩, ⟨14, true, (415869/1000000)⟩, ⟨37, true, (312377/1000000)⟩, ⟨127, true, (195997/1000000)⟩, ⟨17, true, (38747/250000)⟩, ⟨27, true, (61701/500000)⟩, ⟨579, true, (63591/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [13, 10, 57], ⟨123, true, (74547/200000)⟩⟩, ⟨.polynomial 39, [26, 5, 25], ⟨125, true, (217619/500000)⟩⟩, ⟨.polynomial 41, [27, 29, 9], ⟨259, true, (80839/200000)⟩⟩, ⟨.polynomial 53, [27, 20, 26], ⟨156, true, (307559/1000000)⟩⟩, ⟨.polynomial 43, [21, 11, 52], ⟨569, true, (322231/1000000)⟩⟩, ⟨.polynomial 2, [70, 67, 69, 3, 43], ⟨126, true, (152201/1000000)⟩⟩, ⟨.polynomial 3, [70, 3, 69, 68, 44], ⟨269, true, (148017/1000000)⟩⟩, ⟨.polynomial 5, [6, 66, 73, 67, 48], ⟨138, true, (5787/50000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (5787/50000)⟩, ⟨269, true, (148017/1000000)⟩, ⟨126, true, (152201/1000000)⟩, ⟨569, true, (322231/1000000)⟩, ⟨156, true, (307559/1000000)⟩, ⟨259, true, (80839/200000)⟩, ⟨125, true, (217619/500000)⟩, ⟨123, true, (74547/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [27, 13, 63, 14, 73, 77, 43], ⟨47, true, (168043/1000000)⟩⟩, ⟨.polynomial 54, [67, 76, 5, 80, 66, 29, 51], ⟨356, true, (155979/1000000)⟩⟩, ⟨.polynomial 45, [67, 28, 19, 8, 2, 72, 50], ⟨168, true, (112621/1000000)⟩⟩, ⟨.polynomial 14, [37, 3, 78, 69, 31, 68, 56], ⟨568, true, (163859/1000000)⟩⟩, ⟨.polynomial 15, [31, 69, 74, 72, 76, 70, 51], ⟨456, true, (598/3125)⟩⟩, ⟨.polynomial 18, [28, 44, 61, 78, 6, 64, 47], ⟨279, true, (141469/1000000)⟩⟩, ⟨.polynomial 19, [90, 9, 14, 76, 44, 1, 50], ⟨56, true, (33373/200000)⟩⟩, ⟨.polynomial 20, [91, 39, 80, 84, 90, 69, 59], ⟨257, true, (67809/500000)⟩⟩]
def state34 : List Endpoint := [⟨257, true, (67809/500000)⟩, ⟨56, true, (33373/200000)⟩, ⟨279, true, (141469/1000000)⟩, ⟨456, true, (598/3125)⟩, ⟨568, true, (163859/1000000)⟩, ⟨168, true, (112621/1000000)⟩, ⟨356, true, (155979/1000000)⟩, ⟨47, true, (168043/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [35, 65, 68, 20, 13, 67, 52], ⟨157, true, (51861/500000)⟩⟩, ⟨.polynomial 21, [82, 65, 48, 32, 49, 31, 53], ⟨167, true, (10187/100000)⟩⟩, ⟨.polynomial 47, [94, 67, 20, 4, 93, 26, 55], ⟨79, true, (54403/500000)⟩⟩, ⟨.polynomial 23, [10, 24, 70], ⟨14, true, (416031/1000000)⟩⟩, ⟨.polynomial 48, [89, 25, 3], ⟨15, true, (35171/100000)⟩⟩, ⟨.polynomial 49, [6, 88, 9], ⟨58, true, (105931/250000)⟩⟩, ⟨.polynomial 25, [35, 16, 79], ⟨123, true, (372737/1000000)⟩⟩, ⟨.polynomial 26, [87, 85, 10], ⟨245, true, (4717/12500)⟩⟩]
def state35 : List Endpoint := [⟨245, true, (4717/12500)⟩, ⟨123, true, (372737/1000000)⟩, ⟨58, true, (105931/250000)⟩, ⟨15, true, (35171/100000)⟩, ⟨14, true, (416031/1000000)⟩, ⟨79, true, (54403/500000)⟩, ⟨167, true, (10187/100000)⟩, ⟨157, true, (51861/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 27, [8, 28, 7], ⟨125, true, (435337/1000000)⟩⟩, ⟨.polynomial 28, [87, 86, 13], ⟨258, true, (349859/1000000)⟩⟩, ⟨.polynomial 30, [77, 40, 8], ⟨146, true, (34659/100000)⟩⟩, ⟨.polynomial 55, [10, 44, 9], ⟨156, true, (307641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 18, 13, 100, 29, 87, 81], ⟨468, true, (133249/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 12, 34, 98, 105, 5, 94], ⟨247, true, (5634/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 13, 35, 99, 104, 92, 24], ⟨267, true, (50671/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 14, 36, 100, 101, 18, 4], ⟨467, true, (151831/1000000)⟩⟩]
def state36 : List Endpoint := [⟨467, true, (151831/1000000)⟩, ⟨267, true, (50671/500000)⟩, ⟨247, true, (5634/15625)⟩, ⟨468, true, (133249/1000000)⟩, ⟨156, true, (307641/1000000)⟩, ⟨146, true, (34659/100000)⟩, ⟨258, true, (349859/1000000)⟩, ⟨125, true, (435337/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨467, true, (151831/1000000)⟩, ⟨267, true, (50671/500000)⟩, ⟨247, true, (5634/15625)⟩, ⟨468, true, (133249/1000000)⟩, ⟨156, true, (307641/1000000)⟩, ⟨146, true, (34659/100000)⟩, ⟨258, true, (349859/1000000)⟩, ⟨125, true, (435337/1000000)⟩, ⟨245, true, (4717/12500)⟩, ⟨123, true, (372737/1000000)⟩, ⟨58, true, (105931/250000)⟩, ⟨15, true, (35171/100000)⟩, ⟨14, true, (416031/1000000)⟩, ⟨79, true, (54403/500000)⟩, ⟨167, true, (10187/100000)⟩, ⟨157, true, (51861/500000)⟩, ⟨257, true, (67809/500000)⟩, ⟨56, true, (33373/200000)⟩, ⟨279, true, (141469/1000000)⟩, ⟨456, true, (598/3125)⟩, ⟨168, true, (112621/1000000)⟩, ⟨356, true, (155979/1000000)⟩, ⟨47, true, (168043/1000000)⟩, ⟨138, true, (5787/50000)⟩, ⟨569, true, (322231/1000000)⟩, ⟨37, true, (312377/1000000)⟩, ⟨127, true, (195997/1000000)⟩, ⟨27, true, (61701/500000)⟩, ⟨16, true, (17129/100000)⟩, ⟨567, true, (102049/1000000)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (539902724997/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 35, 36, 38, 43, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 20, 66, 28, 76, 9, 65], ⟨236, true, (127549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [40, 22, 62, 0, 28, 26, 69], ⟨67, true, (15799/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [40, 21, 63, 65, 76, 14, 13], ⟨16, true, (10713/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [41, 22, 64, 66, 67, 10], ⟨126, true, (76107/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 9, 0, 67, 69, 62, 27], ⟨368, true, (23853/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [42, 55, 31, 7, 67, 36], ⟨479, true, (56933/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 20, 6, 56, 57, 55, 30], ⟨579, true, (127187/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [40, 54, 1, 7, 82, 80, 37], ⟨27, true, (30851/250000)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (30851/250000)⟩, ⟨579, true, (127187/1000000)⟩, ⟨479, true, (56933/500000)⟩, ⟨368, true, (23853/250000)⟩, ⟨126, true, (76107/500000)⟩, ⟨16, true, (10713/62500)⟩, ⟨67, true, (15799/125000)⟩, ⟨236, true, (127549/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [41, 55, 2, 8, 20, 5, 75], ⟨17, true, (38771/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [42, 56, 3, 9, 73, 5, 41], ⟨127, true, (49/250)⟩⟩, ⟨.polynomial 33, [81, 8, 65], ⟨37, true, (39049/125000)⟩⟩, ⟨.polynomial 34, [33, 2, 61], ⟨14, true, (416127/1000000)⟩⟩, ⟨.polynomial 35, [81, 78, 15], ⟨48, true, (319249/1000000)⟩⟩, ⟨.polynomial 36, [35, 26, 7], ⟨49, true, (78143/200000)⟩⟩, ⟨.polynomial 38, [13, 10, 70], ⟨123, true, (372763/1000000)⟩⟩, ⟨.polynomial 39, [31, 5, 30], ⟨125, true, (21767/50000)⟩⟩]
def state38 : List Endpoint := [⟨125, true, (21767/50000)⟩, ⟨123, true, (372763/1000000)⟩, ⟨49, true, (78143/200000)⟩, ⟨48, true, (319249/1000000)⟩, ⟨14, true, (416127/1000000)⟩, ⟨37, true, (39049/125000)⟩, ⟨127, true, (49/250)⟩, ⟨17, true, (38771/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 41, [32, 34, 9], ⟨259, true, (202137/500000)⟩⟩, ⟨.polynomial 42, [67, 17, 31], ⟨146, true, (346701/1000000)⟩⟩, ⟨.polynomial 43, [47, 11, 65], ⟨569, true, (80559/250000)⟩⟩, ⟨.polynomial 2, [83, 80, 82, 3, 57], ⟨126, true, (30443/200000)⟩⟩, ⟨.polynomial 3, [83, 3, 82, 81, 58], ⟨269, true, (37007/250000)⟩⟩, ⟨.polynomial 5, [6, 79, 86, 80, 61], ⟨138, true, (3617/31250)⟩⟩, ⟨.polynomial 44, [30, 13, 76, 14, 86, 90, 57], ⟨47, true, (21011/125000)⟩⟩, ⟨.polynomial 10, [82, 89, 5, 93, 79, 10, 64], ⟨346, true, (6883/50000)⟩⟩]
def state39 : List Endpoint := [⟨346, true, (6883/50000)⟩, ⟨47, true, (21011/125000)⟩, ⟨138, true, (3617/31250)⟩, ⟨269, true, (37007/250000)⟩, ⟨126, true, (30443/200000)⟩, ⟨569, true, (80559/250000)⟩, ⟨146, true, (346701/1000000)⟩, ⟨259, true, (202137/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 54, [81, 90, 28, 94, 80, 34, 65], ⟨356, true, (78019/500000)⟩⟩, ⟨.polynomial 45, [81, 31, 20, 9, 3, 86, 64], ⟨168, true, (28167/250000)⟩⟩, ⟨.polynomial 14, [43, 4, 92, 83, 36, 82, 70], ⟨568, true, (163939/1000000)⟩⟩, ⟨.polynomial 17, [99, 77, 95, 86, 16, 81, 70], ⟨357, true, (173331/1000000)⟩⟩, ⟨.polynomial 18, [29, 59, 75, 92, 7, 78, 62], ⟨279, true, (4421/31250)⟩⟩, ⟨.polynomial 19, [104, 10, 15, 90, 59, 48, 65], ⟨56, true, (166901/1000000)⟩⟩, ⟨.polynomial 20, [105, 45, 94, 98, 104, 83, 73], ⟨257, true, (8477/62500)⟩⟩, ⟨.polynomial 46, [39, 79, 82, 21, 14, 81, 67], ⟨157, true, (103731/1000000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (103731/1000000)⟩, ⟨257, true, (8477/62500)⟩, ⟨56, true, (166901/1000000)⟩, ⟨279, true, (4421/31250)⟩, ⟨357, true, (173331/1000000)⟩, ⟨568, true, (163939/1000000)⟩, ⟨168, true, (28167/250000)⟩, ⟨356, true, (78019/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨157, true, (103731/1000000)⟩, ⟨257, true, (8477/62500)⟩, ⟨56, true, (166901/1000000)⟩, ⟨279, true, (4421/31250)⟩, ⟨357, true, (173331/1000000)⟩, ⟨568, true, (163939/1000000)⟩, ⟨168, true, (28167/250000)⟩, ⟨356, true, (78019/500000)⟩, ⟨346, true, (6883/50000)⟩, ⟨47, true, (21011/125000)⟩, ⟨138, true, (3617/31250)⟩, ⟨126, true, (30443/200000)⟩, ⟨569, true, (80559/250000)⟩, ⟨48, true, (319249/1000000)⟩, ⟨14, true, (416127/1000000)⟩, ⟨127, true, (49/250)⟩, ⟨17, true, (38771/250000)⟩, ⟨27, true, (30851/250000)⟩, ⟨579, true, (127187/1000000)⟩, ⟨479, true, (56933/500000)⟩, ⟨16, true, (10713/62500)⟩, ⟨236, true, (127549/1000000)⟩, ⟨467, true, (151831/1000000)⟩, ⟨267, true, (50671/500000)⟩, ⟨245, true, (4717/12500)⟩, ⟨456, true, (598/3125)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52006439033/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22521561/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 19, 20, 22, 23, 24, 25, 26, 29, 31, 32, 33, 40, 51, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 21, [59, 43, 27, 23, 28, 22, 32], ⟨167, true, (101883/1000000)⟩⟩, ⟨.polynomial 47, [70, 45, 15, 4, 69, 20, 34], ⟨79, true, (2177/20000)⟩⟩, ⟨.polynomial 23, [11, 18, 48], ⟨14, true, (104043/250000)⟩⟩, ⟨.polynomial 48, [66, 19, 3], ⟨15, true, (70363/200000)⟩⟩, ⟨.polynomial 49, [6, 65, 9], ⟨58, true, (2649/6250)⟩⟩, ⟨.polynomial 25, [26, 16, 56], ⟨123, true, (93191/250000)⟩⟩, ⟨.polynomial 27, [7, 21, 6], ⟨125, true, (435363/1000000)⟩⟩, ⟨.polynomial 29, [8, 10, 25], ⟨259, true, (404291/1000000)⟩⟩]
def state41 : List Endpoint := [⟨259, true, (404291/1000000)⟩, ⟨125, true, (435363/1000000)⟩, ⟨123, true, (93191/250000)⟩, ⟨58, true, (2649/6250)⟩, ⟨15, true, (70363/200000)⟩, ⟨14, true, (104043/250000)⟩, ⟨79, true, (2177/20000)⟩, ⟨167, true, (101883/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 30, [54, 30, 7], ⟨146, true, (173357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 17, 73, 75, 72, 13, 58], ⟨567, true, (2041/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 17, 12, 76, 23, 63, 58], ⟨468, true, (66639/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 11, 27, 74, 80, 35, 70], ⟨247, true, (36059/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 12, 28, 75, 79, 68, 23], ⟨267, true, (3167/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 13, 29, 76, 77, 38, 4], ⟨467, true, (151863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 20, 75, 34, 84, 8, 74], ⟨236, true, (127553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [49, 40, 71, 73, 83, 12, 11], ⟨16, true, (171441/1000000)⟩⟩]
def state42 : List Endpoint := [⟨16, true, (171441/1000000)⟩, ⟨236, true, (127553/1000000)⟩, ⟨467, true, (151863/1000000)⟩, ⟨267, true, (3167/31250)⟩, ⟨247, true, (36059/100000)⟩, ⟨468, true, (66639/500000)⟩, ⟨567, true, (2041/20000)⟩, ⟨146, true, (173357/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [50, 41, 72, 74, 75, 9], ⟨126, true, (76109/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [51, 42, 73, 75, 74, 9], ⟨269, true, (14803/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 9, 1, 76, 78, 71, 28], ⟨368, true, (95413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 65, 34, 7, 76, 46], ⟨479, true, (28467/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [50, 19, 6, 66, 67, 65, 32], ⟨579, true, (31797/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [50, 64, 1, 7, 18, 5, 83], ⟨17, true, (19389/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [51, 65, 2, 8, 81, 5, 50], ⟨127, true, (196001/1000000)⟩⟩, ⟨.polynomial 34, [32, 1, 69], ⟨14, true, (2081/5000)⟩⟩]
def state43 : List Endpoint := [⟨14, true, (2081/5000)⟩, ⟨127, true, (196001/1000000)⟩, ⟨17, true, (19389/125000)⟩, ⟨579, true, (31797/250000)⟩, ⟨479, true, (28467/250000)⟩, ⟨368, true, (95413/1000000)⟩, ⟨269, true, (14803/100000)⟩, ⟨126, true, (76109/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 35, [88, 85, 13], ⟨48, true, (159639/500000)⟩⟩, ⟨.polynomial 36, [34, 23, 5], ⟨49, true, (195403/500000)⟩⟩, ⟨.polynomial 38, [11, 9, 77], ⟨123, true, (372771/1000000)⟩⟩, ⟨.polynomial 41, [28, 30, 6], ⟨259, true, (101073/250000)⟩⟩, ⟨.polynomial 53, [28, 18, 27], ⟨156, true, (19229/62500)⟩⟩, ⟨.polynomial 43, [19, 8, 72], ⟨569, true, (161119/500000)⟩⟩, ⟨.polynomial 5, [3, 83, 90, 84, 66], ⟨138, true, (23149/200000)⟩⟩, ⟨.polynomial 44, [55, 9, 81, 48, 90, 94, 62], ⟨47, true, (1681/10000)⟩⟩]
def state44 : List Endpoint := [⟨47, true, (1681/10000)⟩, ⟨138, true, (23149/200000)⟩, ⟨569, true, (161119/500000)⟩, ⟨156, true, (19229/62500)⟩, ⟨259, true, (101073/250000)⟩, ⟨123, true, (372771/1000000)⟩, ⟨49, true, (195403/500000)⟩, ⟨48, true, (159639/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨47, true, (1681/10000)⟩, ⟨138, true, (23149/200000)⟩, ⟨569, true, (161119/500000)⟩, ⟨156, true, (19229/62500)⟩, ⟨259, true, (101073/250000)⟩, ⟨49, true, (195403/500000)⟩, ⟨48, true, (159639/500000)⟩, ⟨14, true, (2081/5000)⟩, ⟨127, true, (196001/1000000)⟩, ⟨17, true, (19389/125000)⟩, ⟨479, true, (28467/250000)⟩, ⟨368, true, (95413/1000000)⟩, ⟨269, true, (14803/100000)⟩, ⟨236, true, (127553/1000000)⟩, ⟨467, true, (151863/1000000)⟩, ⟨267, true, (3167/31250)⟩, ⟨567, true, (2041/20000)⟩, ⟨58, true, (2649/6250)⟩, ⟨157, true, (103731/1000000)⟩, ⟨56, true, (166901/1000000)⟩, ⟨27, true, (30851/250000)⟩, ⟨245, true, (4717/12500)⟩, ⟨456, true, (598/3125)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 22, 27, 32, 34, 49, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [46, 53, 3, 57, 45, 17, 33], ⟨356, true, (19507/125000)⟩⟩, ⟨.polynomial 14, [20, 2, 54, 47, 18, 46, 37], ⟨568, true, (81981/500000)⟩⟩, ⟨.polynomial 18, [17, 26, 40, 53, 14, 42, 29], ⟨279, true, (141473/1000000)⟩⟩, ⟨.polynomial 19, [63, 5, 8, 52, 26, 25, 32], ⟨56, true, (166911/1000000)⟩⟩, ⟨.polynomial 20, [64, 22, 55, 59, 63, 47, 39], ⟨257, true, (27127/200000)⟩⟩, ⟨.polynomial 46, [26, 44, 46, 13, 9, 45, 34], ⟨157, true, (103733/1000000)⟩⟩, ⟨.polynomial 21, [57, 44, 30, 21, 31, 20, 35], ⟨167, true, (101887/1000000)⟩⟩, ⟨.polynomial 47, [67, 46, 14, 4, 66, 17, 37], ⟨79, true, (108863/1000000)⟩⟩]
def state45 : List Endpoint := [⟨79, true, (108863/1000000)⟩, ⟨167, true, (101887/1000000)⟩, ⟨157, true, (103733/1000000)⟩, ⟨257, true, (27127/200000)⟩, ⟨56, true, (166911/1000000)⟩, ⟨279, true, (141473/1000000)⟩, ⟨568, true, (81981/500000)⟩, ⟨356, true, (19507/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 23, [8, 17, 48], ⟨14, true, (104053/250000)⟩⟩, ⟨.polynomial 56, [9, 1, 19], ⟨49, true, (390831/1000000)⟩⟩, ⟨.polynomial 48, [65, 19, 4], ⟨15, true, (70369/200000)⟩⟩, ⟨.polynomial 49, [7, 64, 9], ⟨58, true, (423873/1000000)⟩⟩, ⟨.polynomial 27, [7, 20, 6], ⟨125, true, (435369/1000000)⟩⟩, ⟨.polynomial 28, [62, 61, 11], ⟨258, true, (174981/500000)⟩⟩, ⟨.polynomial 30, [54, 28, 7], ⟨146, true, (1387/4000)⟩⟩, ⟨.polynomial 55, [9, 31, 8], ⟨156, true, (30767/100000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (30767/100000)⟩, ⟨146, true, (1387/4000)⟩, ⟨258, true, (174981/500000)⟩, ⟨125, true, (435369/1000000)⟩, ⟨58, true, (423873/1000000)⟩, ⟨15, true, (70369/200000)⟩, ⟨49, true, (390831/1000000)⟩, ⟨14, true, (104053/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 15, 12, 74, 22, 63, 58], ⟨468, true, (133287/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 11, 26, 72, 73, 39, 2], ⟨467, true, (151873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [49, 40, 67, 68, 77, 9, 7], ⟨16, true, (171451/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [50, 41, 68, 69, 70, 6], ⟨126, true, (152219/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [46, 58, 30, 2, 11, 1, 74], ⟨17, true, (155119/1000000)⟩⟩, ⟨.polynomial 35, [77, 74, 4], ⟨48, true, (319287/1000000)⟩⟩, ⟨.polynomial 57, [77, 1, 16], ⟨15, true, (87963/250000)⟩⟩, ⟨.polynomial 38, [36, 3, 68], ⟨123, true, (93193/250000)⟩⟩]
def state47 : List Endpoint := [⟨123, true, (93193/250000)⟩, ⟨15, true, (87963/250000)⟩, ⟨48, true, (319287/1000000)⟩, ⟨17, true, (155119/1000000)⟩, ⟨126, true, (152219/1000000)⟩, ⟨16, true, (171451/1000000)⟩, ⟨467, true, (151873/1000000)⟩, ⟨468, true, (133287/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨123, true, (93193/250000)⟩, ⟨15, true, (87963/250000)⟩, ⟨48, true, (319287/1000000)⟩, ⟨17, true, (155119/1000000)⟩, ⟨126, true, (152219/1000000)⟩, ⟨16, true, (171451/1000000)⟩, ⟨467, true, (151873/1000000)⟩, ⟨156, true, (30767/100000)⟩, ⟨258, true, (174981/500000)⟩, ⟨125, true, (435369/1000000)⟩, ⟨58, true, (423873/1000000)⟩, ⟨49, true, (390831/1000000)⟩, ⟨157, true, (103733/1000000)⟩, ⟨138, true, (23149/200000)⟩, ⟨569, true, (161119/500000)⟩, ⟨479, true, (28467/250000)⟩, ⟨368, true, (95413/1000000)⟩, ⟨267, true, (3167/31250)⟩, ⟨27, true, (30851/250000)⟩, ⟨245, true, (4717/12500)⟩, ⟨456, true, (598/3125)⟩, ⟨29, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (627687/1000000)⟩, ⟨125, false, (25919126359/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66769311/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 18, 25, 26, 34, 35, 39, 44, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 61, 62, 64, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 44, [19, 3, 35, 18, 41, 45, 25], ⟨47, true, (21013/125000)⟩⟩, ⟨.polynomial 54, [38, 44, 8, 48, 37, 11, 30], ⟨356, true, (7803/50000)⟩⟩, ⟨.polynomial 45, [38, 10, 18, 11, 15, 41, 30], ⟨168, true, (22537/200000)⟩⟩, ⟨.polynomial 19, [53, 17, 14, 42, 24, 23, 29], ⟨56, true, (83457/500000)⟩⟩, ⟨.polynomial 21, [45, 36, 26, 21, 27, 10, 30], ⟨167, true, (1592/15625)⟩⟩, ⟨.polynomial 23, [4, 8, 38], ⟨14, true, (416223/1000000)⟩⟩, ⟨.polynomial 30, [39, 12, 1], ⟨146, true, (346761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [38, 5, 3, 55, 9, 45, 41], ⟨468, true, (13329/100000)⟩⟩]
def state48 : List Endpoint := [⟨468, true, (13329/100000)⟩, ⟨146, true, (346761/1000000)⟩, ⟨14, true, (416223/1000000)⟩, ⟨167, true, (1592/15625)⟩, ⟨56, true, (83457/500000)⟩, ⟨168, true, (22537/200000)⟩, ⟨356, true, (7803/50000)⟩, ⟨47, true, (21013/125000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 20, 11, 53, 54, 28, 1], ⟨467, true, (243/1600)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [38, 6, 52, 14, 60, 9, 51], ⟨236, true, (63777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [37, 30, 49, 50, 59, 4, 11], ⟨16, true, (171453/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [35, 43, 26, 2, 5, 0, 55], ⟨17, true, (155121/1000000)⟩⟩, ⟨.polynomial 35, [58, 55, 4], ⟨48, true, (31929/100000)⟩⟩, ⟨.polynomial 38, [3, 17, 49], ⟨123, true, (372773/1000000)⟩⟩, ⟨.polynomial 44, [33, 2, 49, 32, 55, 59, 39], ⟨47, true, (33621/200000)⟩⟩, ⟨.polynomial 23, [0, 3, 48], ⟨14, true, (208113/500000)⟩⟩]
def state49 : List Endpoint := [⟨14, true, (208113/500000)⟩, ⟨47, true, (33621/200000)⟩, ⟨123, true, (372773/1000000)⟩, ⟨48, true, (31929/100000)⟩, ⟨17, true, (155121/1000000)⟩, ⟨16, true, (171453/1000000)⟩, ⟨236, true, (63777/500000)⟩, ⟨467, true, (243/1600)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-31929/100000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-208113/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-372773/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-161119/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (31929/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((31929/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (208113/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((208113/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (372773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((372773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (161119/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((161119/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(460269/1000000)), ((31/251),(220939/500000)), ((274403/500000),(220/251)), ((435949/1000000),(220/251)), ((529671/1000000),(220/251)), ((109903/200000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((2673/10000),(110777/200000)), ((49691/100000),(156699/200000)), ((718487/1000000),1), ((31/251),(111441/200000)), ((31/251),(116303/250000)), ((743473/1000000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(108671/250000)⟩, ⟨0,11,false,(111441/200000)⟩, ⟨1,0,false,(460269/1000000)⟩, ⟨2,2,true,(274403/500000)⟩, ⟨3,10,true,(718487/1000000)⟩, ⟨4,12,false,(116303/250000)⟩, ⟨0,3,true,(435949/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  exact coordinate_bounds p hbox hs hstate49


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmpm
