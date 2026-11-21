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

/-! The scalar contradiction of the BC/FS route BoundsRpmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmpmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2611937041581/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2611937041581/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (1,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (52/125) (38/125) (38/125) (16384/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (52/125) (10941370051/63001000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 1 0 2 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 41, 59, 43, 5], ⟨24, true, (188773/1000000)⟩⟩, ⟨.polynomial 1, [58, 37, 54, 39, 18], ⟨358, true, (1583/15625)⟩⟩, ⟨.polynomial 2, [59, 36, 57, 37, 17], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 3, [59, 1, 56, 38, 19], ⟨138, true, (4017/20000)⟩⟩, ⟨.polynomial 4, [42, 53, 35, 58, 41, 54, 7], ⟨47, true, (9883/100000)⟩⟩, ⟨.polynomial 5, [62, 47, 2, 4, 60, 49, 15], ⟨56, true, (140933/1000000)⟩⟩, ⟨.polynomial 6, [62, 48, 40, 5, 61, 49, 16], ⟨16, true, (4151/31250)⟩⟩, ⟨.polynomial 7, [45, 68, 59, 53, 64, 49, 24], ⟨256, true, (46529/500000)⟩⟩]
def state0 : List Endpoint := [⟨256, true, (46529/500000)⟩, ⟨16, true, (4151/31250)⟩, ⟨56, true, (140933/1000000)⟩, ⟨47, true, (9883/100000)⟩, ⟨138, true, (4017/20000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, true, (1583/15625)⟩, ⟨24, true, (188773/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [45, 48, 35, 53, 42, 49, 13], ⟨346, true, (55147/500000)⟩⟩, ⟨.polynomial 9, [8, 43, 51, 65, 70, 46, 17], ⟨46, true, (127551/1000000)⟩⟩, ⟨.polynomial 10, [52, 6, 50, 47, 51, 44, 18], ⟨468, true, (129253/1000000)⟩⟩, ⟨.polynomial 11, [68, 37, 61, 48, 65, 42, 24], ⟨357, true, (33041/200000)⟩⟩, ⟨.polynomial 12, [67, 5, 46], ⟨13, true, (19927/62500)⟩⟩, ⟨.polynomial 13, [8, 62, 39], ⟨14, true, (28483/100000)⟩⟩, ⟨.polynomial 14, [56, 54, 3], ⟨248, true, (315253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [31, 12, 9, 70, 26, 17], ⟨569, false, (131451/200000)⟩⟩]
def state1 : List Endpoint := [⟨569, false, (131451/200000)⟩, ⟨248, true, (315253/1000000)⟩, ⟨14, true, (28483/100000)⟩, ⟨13, true, (19927/62500)⟩, ⟨357, true, (33041/200000)⟩, ⟨468, true, (129253/1000000)⟩, ⟨46, true, (127551/1000000)⟩, ⟨346, true, (55147/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [31, 50, 9, 71, 68, 54, 47], ⟨456, true, (65287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, true⟩, [32, 51, 10, 72, 30, 21], ⟨146, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [33, 52, 11, 73, 30, 21], ⟨156, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [33, 51, 66, 74, 69, 7, 40], ⟨567, true, (13117/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [32, 44, 69, 70, 10, 3, 47], ⟨467, true, (149317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [31, 12, 63, 67, 84, 78, 73], ⟨56, true, (111917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [32, 13, 64, 68, 84, 9, 8], ⟨16, true, (151853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 14, 65, 69, 83, 77, 18], ⟨67, true, (120031/1000000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (120031/1000000)⟩, ⟨16, true, (151853/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨467, true, (149317/1000000)⟩, ⟨567, true, (13117/125000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [33, 21, 16, 70, 9, 60, 53], ⟨468, true, (137059/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,9, true⟩, [32, 0, 65, 67, 31, 25], ⟨469, false, (45479/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 46, 5, 52, 54, 49, 48], ⟨579, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [1, 45, 52, 6, 26, 88, 85], ⟨27, true, (2631/25000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [12, 46, 1, 8, 79, 5, 76], ⟨17, true, (129751/1000000)⟩⟩, ⟨.polynomial 15, [86, 43], ⟨58, true, (245491/1000000)⟩⟩, ⟨.polynomial 16, [85, 7, 64], ⟨13, true, (337853/1000000)⟩⟩, ⟨.polynomial 17, [86, 7, 64], ⟨37, true, (306031/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (306031/1000000)⟩, ⟨13, true, (337853/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨17, true, (129751/1000000)⟩, ⟨27, true, (2631/25000)⟩, ⟨579, true, (29129/250000)⟩, ⟨469, false, (45479/62500)⟩, ⟨468, true, (137059/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, true, (306031/1000000)⟩, ⟨13, true, (337853/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨17, true, (129751/1000000)⟩, ⟨27, true, (2631/25000)⟩, ⟨579, true, (29129/250000)⟩, ⟨469, false, (45479/62500)⟩, ⟨468, true, (137059/1000000)⟩, ⟨16, true, (151853/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨467, true, (149317/1000000)⟩, ⟨567, true, (13117/125000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 29, 33, 35, 37, 41, 42, 43, 45, 48, 49, 50, 51, 52, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 85, 87, 89, 90, 91, 93, 94, 96] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 18, [51, 3, 30], ⟨15, true, (315751/1000000)⟩⟩, ⟨.polynomial 19, [45, 44, 8], ⟨248, true, (323059/1000000)⟩⟩, ⟨.polynomial 20, [34, 12, 30], ⟨146, true, (335317/1000000)⟩⟩, ⟨.polynomial 21, [13, 34, 29], ⟨469, true, (335317/1000000)⟩⟩, ⟨.polynomial 22, [15, 9, 30], ⟨569, true, (78613/250000)⟩⟩, ⟨.polynomial 23, [6, 7, 57, 4, 29], ⟨18, true, (97567/500000)⟩⟩, ⟨.polynomial 0, [64, 4, 62, 51, 25], ⟨24, true, (38731/200000)⟩⟩, ⟨.polynomial 24, [53, 60, 21, 66, 51, 61, 32], ⟨256, true, (93157/1000000)⟩⟩]
def state4 : List Endpoint := [⟨256, true, (93157/1000000)⟩, ⟨24, true, (38731/200000)⟩, ⟨18, true, (97567/500000)⟩, ⟨569, true, (78613/250000)⟩, ⟨469, true, (335317/1000000)⟩, ⟨146, true, (335317/1000000)⟩, ⟨248, true, (323059/1000000)⟩, ⟨15, true, (315751/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 4, [49, 11, 44, 8, 48, 59, 26], ⟨47, true, (107817/1000000)⟩⟩, ⟨.polynomial 8, [49, 52, 6, 56, 47, 7, 28], ⟨346, true, (15177/125000)⟩⟩, ⟨.polynomial 11, [64, 42, 61, 50, 10, 46, 33], ⟨357, true, (84819/500000)⟩⟩, ⟨.polynomial 25, [69, 18, 5, 55, 67, 8, 30], ⟨46, true, (148269/1000000)⟩⟩, ⟨.polynomial 26, [11, 38, 20, 17, 21, 39, 24], ⟨79, true, (46973/500000)⟩⟩, ⟨.polynomial 13, [4, 16, 45], ⟨14, true, (41321/125000)⟩⟩, ⟨.polynomial 27, [65, 1, 19], ⟨59, true, (151731/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [40, 5, 3, 68, 66, 4, 50], ⟨567, true, (106751/1000000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (106751/1000000)⟩, ⟨59, true, (151731/500000)⟩, ⟨14, true, (41321/125000)⟩, ⟨79, true, (46973/500000)⟩, ⟨46, true, (148269/1000000)⟩, ⟨357, true, (84819/500000)⟩, ⟨346, true, (15177/125000)⟩, ⟨47, true, (107817/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [39, 48, 19, 7, 1, 49, 45], ⟨579, true, (118993/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [39, 0, 4, 68, 5, 31, 13], ⟨467, true, (81307/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 8, 62, 66, 76, 19, 4], ⟨16, true, (80489/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 9, 63, 67, 23, 19, 10], ⟨67, true, (16737/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [40, 36, 12, 68, 18, 59, 54], ⟨468, true, (138607/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [34, 49, 3, 53, 54, 50, 16], ⟨579, true, (60499/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [28, 48, 53, 4, 15, 79, 77], ⟨27, true, (13233/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [38, 49, 1, 7, 22, 4, 73], ⟨17, true, (137033/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (137033/1000000)⟩, ⟨27, true, (13233/125000)⟩, ⟨579, true, (60499/500000)⟩, ⟨468, true, (138607/1000000)⟩, ⟨67, true, (16737/125000)⟩, ⟨16, true, (80489/500000)⟩, ⟨467, true, (81307/500000)⟩, ⟨579, true, (118993/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 16, [77, 5, 62], ⟨13, true, (173489/500000)⟩⟩, ⟨.polynomial 17, [78, 5, 62], ⟨37, true, (39987/125000)⟩⟩, ⟨.polynomial 18, [77, 2, 56], ⟨15, true, (323033/1000000)⟩⟩, ⟨.polynomial 19, [71, 70, 6], ⟨248, true, (324607/1000000)⟩⟩, ⟨.polynomial 20, [60, 10, 56], ⟨146, true, (174307/500000)⟩⟩, ⟨.polynomial 21, [11, 60, 55], ⟨469, true, (174307/500000)⟩⟩, ⟨.polynomial 22, [14, 8, 56], ⟨569, true, (320749/1000000)⟩⟩, ⟨.polynomial 23, [6, 33, 83, 4, 55], ⟨18, true, (25001/125000)⟩⟩]
def state7 : List Endpoint := [⟨18, true, (25001/125000)⟩, ⟨569, true, (320749/1000000)⟩, ⟨469, true, (174307/500000)⟩, ⟨146, true, (174307/500000)⟩, ⟨248, true, (324607/1000000)⟩, ⟨15, true, (323033/1000000)⟩, ⟨37, true, (39987/125000)⟩, ⟨13, true, (173489/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [90, 4, 88, 77, 51], ⟨24, true, (193827/1000000)⟩⟩, ⟨.polynomial 4, [74, 9, 69, 7, 73, 84, 51], ⟨47, true, (110797/1000000)⟩⟩, ⟨.polynomial 8, [74, 77, 5, 81, 72, 6, 53], ⟨346, true, (123061/1000000)⟩⟩, ⟨.polynomial 11, [89, 67, 86, 75, 9, 71, 58], ⟨357, true, (21489/125000)⟩⟩, ⟨.polynomial 25, [94, 15, 4, 80, 92, 7, 55], ⟨46, true, (153401/1000000)⟩⟩, ⟨.polynomial 26, [10, 63, 18, 15, 46, 64, 49], ⟨79, true, (48677/500000)⟩⟩, ⟨.polynomial 13, [4, 14, 70], ⟨14, true, (34083/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [64, 4, 2, 92, 90, 3, 74], ⟨567, true, (107649/1000000)⟩⟩]
def state8 : List Endpoint := [⟨567, true, (107649/1000000)⟩, ⟨14, true, (34083/100000)⟩, ⟨79, true, (48677/500000)⟩, ⟨46, true, (153401/1000000)⟩, ⟨357, true, (21489/125000)⟩, ⟨346, true, (123061/1000000)⟩, ⟨47, true, (110797/1000000)⟩, ⟨24, true, (193827/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨567, true, (107649/1000000)⟩, ⟨14, true, (34083/100000)⟩, ⟨79, true, (48677/500000)⟩, ⟨46, true, (153401/1000000)⟩, ⟨346, true, (123061/1000000)⟩, ⟨47, true, (110797/1000000)⟩, ⟨24, true, (193827/1000000)⟩, ⟨569, true, (320749/1000000)⟩, ⟨469, true, (174307/500000)⟩, ⟨248, true, (324607/1000000)⟩, ⟨15, true, (323033/1000000)⟩, ⟨37, true, (39987/125000)⟩, ⟨13, true, (173489/500000)⟩, ⟨27, true, (13233/125000)⟩, ⟨579, true, (60499/500000)⟩, ⟨256, true, (93157/1000000)⟩, ⟨469, false, (45479/62500)⟩, ⟨56, true, (111917/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 32, 46, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [28, 14, 2, 55, 3, 20, 8], ⟨467, true, (165483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [28, 5, 50, 53, 63, 13, 2], ⟨16, true, (16371/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [29, 6, 51, 54, 15, 13, 7], ⟨67, true, (68359/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [29, 25, 18, 55, 12, 47, 42], ⟨468, true, (138913/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 37, 3, 41, 42, 38, 11], ⟨579, true, (60897/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [21, 36, 41, 4, 11, 66, 64], ⟨27, true, (52943/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [27, 37, 1, 6, 16, 4, 60], ⟨17, true, (34663/250000)⟩⟩, ⟨.polynomial 28, [8, 30], ⟨18, true, (8083/40000)⟩⟩]
def state9 : List Endpoint := [⟨18, true, (8083/40000)⟩, ⟨17, true, (34663/250000)⟩, ⟨27, true, (52943/500000)⟩, ⟨579, true, (60897/500000)⟩, ⟨468, true, (138913/1000000)⟩, ⟨67, true, (68359/500000)⟩, ⟨16, true, (16371/100000)⟩, ⟨467, true, (165483/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 16, [65, 6, 51], ⟨13, true, (34971/100000)⟩⟩, ⟨.polynomial 17, [66, 6, 51], ⟨37, true, (161359/500000)⟩⟩, ⟨.polynomial 18, [65, 3, 45], ⟨15, true, (81163/250000)⟩⟩, ⟨.polynomial 19, [60, 59, 7], ⟨248, true, (324913/1000000)⟩⟩, ⟨.polynomial 20, [49, 11, 45], ⟨146, true, (351483/1000000)⟩⟩, ⟨.polynomial 21, [12, 49, 44], ⟨469, true, (351483/1000000)⟩⟩, ⟨.polynomial 22, [14, 9, 45], ⟨569, true, (322443/1000000)⟩⟩, ⟨.polynomial 0, [77, 3, 75, 65, 40], ⟨24, true, (193861/1000000)⟩⟩]
def state10 : List Endpoint := [⟨24, true, (193861/1000000)⟩, ⟨569, true, (322443/1000000)⟩, ⟨469, true, (351483/1000000)⟩, ⟨146, true, (351483/1000000)⟩, ⟨248, true, (324913/1000000)⟩, ⟨15, true, (81163/250000)⟩, ⟨37, true, (161359/500000)⟩, ⟨13, true, (34971/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [62, 9, 57, 6, 61, 71, 40], ⟨47, true, (111423/1000000)⟩⟩, ⟨.polynomial 8, [62, 65, 4, 68, 60, 5, 42], ⟨346, true, (123413/1000000)⟩⟩, ⟨.polynomial 11, [76, 55, 73, 63, 8, 59, 47], ⟨357, true, (1379/8000)⟩⟩, ⟨.polynomial 25, [81, 15, 11, 68, 79, 6, 44], ⟨46, true, (77309/500000)⟩⟩, ⟨.polynomial 26, [9, 51, 18, 15, 37, 52, 38], ⟨79, true, (491/5000)⟩⟩, ⟨.polynomial 13, [4, 14, 58], ⟨14, true, (13723/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [52, 4, 2, 79, 77, 3, 62], ⟨567, true, (26963/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [51, 18, 2, 78, 3, 43, 9], ⟨467, true, (166139/1000000)⟩⟩]
def state11 : List Endpoint := [⟨467, true, (166139/1000000)⟩, ⟨567, true, (26963/250000)⟩, ⟨14, true, (13723/40000)⟩, ⟨79, true, (491/5000)⟩, ⟨46, true, (77309/500000)⟩, ⟨357, true, (1379/8000)⟩, ⟨346, true, (123413/1000000)⟩, ⟨47, true, (111423/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [51, 6, 73, 76, 86, 15, 2], ⟨16, true, (164411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 7, 74, 77, 19, 15, 8], ⟨67, true, (6861/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [52, 48, 41, 78, 14, 70, 65], ⟨468, true, (69487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [46, 60, 3, 64, 65, 61, 12], ⟨579, true, (15251/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [44, 59, 64, 4, 12, 89, 87], ⟨27, true, (10589/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [50, 60, 1, 6, 18, 4, 83], ⟨17, true, (69517/500000)⟩⟩, ⟨.polynomial 28, [8, 53], ⟨18, true, (101703/500000)⟩⟩, ⟨.polynomial 16, [88, 6, 74], ⟨13, true, (350411/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (350411/1000000)⟩, ⟨18, true, (101703/500000)⟩, ⟨17, true, (69517/500000)⟩, ⟨27, true, (10589/100000)⟩, ⟨579, true, (15251/125000)⟩, ⟨468, true, (69487/500000)⟩, ⟨67, true, (6861/50000)⟩, ⟨16, true, (164411/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨13, true, (350411/1000000)⟩, ⟨18, true, (101703/500000)⟩, ⟨17, true, (69517/500000)⟩, ⟨27, true, (10589/100000)⟩, ⟨579, true, (15251/125000)⟩, ⟨468, true, (69487/500000)⟩, ⟨67, true, (6861/50000)⟩, ⟨16, true, (164411/1000000)⟩, ⟨467, true, (166139/1000000)⟩, ⟨567, true, (26963/250000)⟩, ⟨256, true, (93157/1000000)⟩, ⟨469, false, (45479/62500)⟩, ⟨56, true, (111917/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [52, 6, 37], ⟨37, true, (16161/50000)⟩⟩, ⟨.polynomial 18, [51, 3, 31], ⟨15, true, (162517/500000)⟩⟩, ⟨.polynomial 19, [46, 45, 7], ⟨248, true, (162487/500000)⟩⟩, ⟨.polynomial 20, [35, 11, 31], ⟨146, true, (352139/1000000)⟩⟩, ⟨.polynomial 21, [12, 35, 30], ⟨469, true, (352139/1000000)⟩⟩, ⟨.polynomial 22, [14, 9, 31], ⟨569, true, (16143/50000)⟩⟩, ⟨.polynomial 0, [63, 3, 61, 51, 26], ⟨24, true, (193867/1000000)⟩⟩, ⟨.polynomial 4, [48, 9, 43, 6, 47, 57, 26], ⟨47, true, (111547/1000000)⟩⟩]
def state13 : List Endpoint := [⟨47, true, (111547/1000000)⟩, ⟨24, true, (193867/1000000)⟩, ⟨569, true, (16143/50000)⟩, ⟨469, true, (352139/1000000)⟩, ⟨146, true, (352139/1000000)⟩, ⟨248, true, (162487/500000)⟩, ⟨15, true, (162517/500000)⟩, ⟨37, true, (16161/50000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 8, [48, 51, 4, 54, 46, 5, 28], ⟨346, true, (123493/1000000)⟩⟩, ⟨.polynomial 11, [62, 41, 59, 49, 8, 45, 33], ⟨357, true, (86229/500000)⟩⟩, ⟨.polynomial 25, [67, 15, 11, 54, 65, 6, 30], ⟨46, true, (15499/100000)⟩⟩, ⟨.polynomial 26, [9, 37, 18, 15, 23, 38, 24], ⟨79, true, (6151/62500)⟩⟩, ⟨.polynomial 13, [4, 14, 44], ⟨14, true, (343581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [38, 4, 2, 65, 63, 3, 48], ⟨567, true, (107903/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [37, 18, 2, 64, 3, 29, 9], ⟨467, true, (41577/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 6, 59, 62, 72, 15, 2], ⟨16, true, (164581/1000000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (164581/1000000)⟩, ⟨467, true, (41577/250000)⟩, ⟨567, true, (107903/1000000)⟩, ⟨14, true, (343581/1000000)⟩, ⟨79, true, (6151/62500)⟩, ⟨46, true, (15499/100000)⟩, ⟨357, true, (86229/500000)⟩, ⟨346, true, (123493/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 7, 60, 63, 19, 15, 8], ⟨67, true, (137311/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [38, 34, 27, 64, 14, 56, 51], ⟨468, true, (69493/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 46, 3, 50, 51, 47, 12], ⟨579, true, (122061/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [30, 45, 50, 4, 12, 75, 73], ⟨27, true, (105891/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [36, 46, 1, 6, 18, 4, 69], ⟨17, true, (1113/8000)⟩⟩, ⟨.polynomial 28, [8, 39], ⟨18, true, (101853/500000)⟩⟩, ⟨.polynomial 16, [74, 6, 60], ⟨13, true, (350581/1000000)⟩⟩, ⟨.polynomial 17, [75, 6, 60], ⟨37, true, (323311/1000000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (323311/1000000)⟩, ⟨13, true, (350581/1000000)⟩, ⟨18, true, (101853/500000)⟩, ⟨17, true, (1113/8000)⟩, ⟨27, true, (105891/1000000)⟩, ⟨579, true, (122061/1000000)⟩, ⟨468, true, (69493/500000)⟩, ⟨67, true, (137311/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 18, [74, 3, 54], ⟨15, true, (2601/8000)⟩⟩, ⟨.polynomial 19, [69, 68, 7], ⟨248, true, (162493/500000)⟩⟩, ⟨.polynomial 20, [58, 11, 54], ⟨146, true, (88077/250000)⟩⟩, ⟨.polynomial 21, [12, 58, 53], ⟨469, true, (88077/250000)⟩⟩, ⟨.polynomial 22, [14, 9, 54], ⟨569, true, (80741/250000)⟩⟩, ⟨.polynomial 4, [70, 8, 65, 5, 69, 79, 48], ⟨47, true, (111573/1000000)⟩⟩, ⟨.polynomial 8, [70, 73, 3, 76, 68, 4, 50], ⟨346, true, (123513/1000000)⟩⟩, ⟨.polynomial 11, [84, 63, 81, 71, 7, 67, 55], ⟨357, true, (21559/125000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (21559/125000)⟩, ⟨346, true, (123513/1000000)⟩, ⟨47, true, (111573/1000000)⟩, ⟨569, true, (80741/250000)⟩, ⟨469, true, (88077/250000)⟩, ⟨146, true, (88077/250000)⟩, ⟨248, true, (162493/500000)⟩, ⟨15, true, (2601/8000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [89, 14, 10, 76, 87, 5, 52], ⟨46, true, (155081/1000000)⟩⟩, ⟨.polynomial 26, [8, 59, 17, 14, 45, 60, 46], ⟨79, true, (98469/1000000)⟩⟩, ⟨.polynomial 13, [4, 13, 66], ⟨14, true, (171849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [60, 4, 2, 87, 85, 3, 70], ⟨567, true, (53957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [59, 17, 2, 86, 3, 51, 8], ⟨467, true, (166351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [59, 6, 81, 84, 94, 14, 2], ⟨16, true, (82311/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [60, 7, 82, 85, 18, 14, 8], ⟨67, true, (8583/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [60, 56, 49, 86, 13, 78, 73], ⟨468, true, (138989/1000000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (138989/1000000)⟩, ⟨67, true, (8583/62500)⟩, ⟨16, true, (82311/500000)⟩, ⟨467, true, (166351/1000000)⟩, ⟨567, true, (53957/500000)⟩, ⟨14, true, (171849/500000)⟩, ⟨79, true, (98469/1000000)⟩, ⟨46, true, (155081/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨468, true, (138989/1000000)⟩, ⟨67, true, (8583/62500)⟩, ⟨16, true, (82311/500000)⟩, ⟨467, true, (166351/1000000)⟩, ⟨567, true, (53957/500000)⟩, ⟨14, true, (171849/500000)⟩, ⟨569, true, (80741/250000)⟩, ⟨15, true, (2601/8000)⟩, ⟨27, true, (105891/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 11, 15, 20, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 23, 3, 27, 28, 24, 6], ⟨579, true, (61037/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [14, 22, 0, 5, 8, 3, 44], ⟨17, true, (139147/1000000)⟩⟩, ⟨.polynomial 28, [7, 16], ⟨18, true, (8151/40000)⟩⟩, ⟨.polynomial 16, [49, 5, 35], ⟨13, true, (175311/500000)⟩⟩, ⟨.polynomial 17, [50, 5, 35], ⟨37, true, (5052/15625)⟩⟩, ⟨.polynomial 18, [49, 3, 30], ⟨15, true, (325147/1000000)⟩⟩, ⟨.polynomial 19, [44, 43, 6], ⟨248, true, (324989/1000000)⟩⟩, ⟨.polynomial 20, [34, 10, 30], ⟨146, true, (352351/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (352351/1000000)⟩, ⟨248, true, (324989/1000000)⟩, ⟨15, true, (325147/1000000)⟩, ⟨37, true, (5052/15625)⟩, ⟨13, true, (175311/500000)⟩, ⟨18, true, (8151/40000)⟩, ⟨17, true, (139147/1000000)⟩, ⟨579, true, (61037/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 21, [11, 34, 29], ⟨469, true, (352351/1000000)⟩⟩, ⟨.polynomial 22, [13, 8, 30], ⟨569, true, (80747/250000)⟩⟩, ⟨.polynomial 4, [45, 8, 40, 5, 44, 54, 25], ⟨47, true, (55789/500000)⟩⟩, ⟨.polynomial 8, [45, 48, 3, 51, 43, 4, 27], ⟨346, true, (61759/500000)⟩⟩, ⟨.polynomial 11, [59, 39, 56, 46, 7, 42, 31], ⟨357, true, (6899/40000)⟩⟩, ⟨.polynomial 25, [63, 13, 10, 51, 61, 5, 29], ⟨46, true, (155103/1000000)⟩⟩, ⟨.polynomial 26, [8, 35, 16, 13, 23, 36, 24], ⟨79, true, (49241/500000)⟩⟩, ⟨.polynomial 13, [4, 13, 42], ⟨14, true, (13749/40000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (13749/40000)⟩, ⟨79, true, (49241/500000)⟩, ⟨46, true, (155103/1000000)⟩, ⟨357, true, (6899/40000)⟩, ⟨346, true, (61759/500000)⟩, ⟨47, true, (55789/500000)⟩, ⟨569, true, (80747/250000)⟩, ⟨469, true, (352351/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [36, 4, 2, 62, 60, 3, 45], ⟨567, true, (107917/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [35, 16, 2, 61, 3, 29, 8], ⟨467, true, (166361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [35, 6, 56, 59, 68, 14, 2], ⟨16, true, (164631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [36, 7, 57, 60, 27, 14, 8], ⟨67, true, (137331/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [31, 43, 2, 47, 48, 44, 10], ⟨579, true, (122077/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [34, 42, 0, 4, 15, 2, 64], ⟨17, true, (8697/62500)⟩⟩, ⟨.polynomial 28, [6, 36], ⟨18, true, (203791/1000000)⟩⟩, ⟨.polynomial 16, [69, 4, 55], ⟨13, true, (350631/1000000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (350631/1000000)⟩, ⟨18, true, (203791/1000000)⟩, ⟨17, true, (8697/62500)⟩, ⟨579, true, (122077/1000000)⟩, ⟨67, true, (137331/1000000)⟩, ⟨16, true, (164631/1000000)⟩, ⟨467, true, (166361/1000000)⟩, ⟨567, true, (107917/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 17, [70, 4, 55], ⟨37, true, (323331/1000000)⟩⟩, ⟨.polynomial 18, [69, 3, 50], ⟨15, true, (10161/31250)⟩⟩, ⟨.polynomial 20, [53, 8, 49], ⟨146, true, (352361/1000000)⟩⟩, ⟨.polynomial 21, [9, 53, 48], ⟨469, true, (352361/1000000)⟩⟩, ⟨.polynomial 22, [11, 7, 49], ⟨569, true, (161497/500000)⟩⟩, ⟨.polynomial 29, [68, 75, 2, 80, 67, 5, 49], ⟨126, true, (66283/500000)⟩⟩, ⟨.polynomial 4, [65, 8, 60, 5, 64, 74, 45], ⟨47, true, (5579/50000)⟩⟩, ⟨.polynomial 8, [65, 68, 4, 71, 63, 24, 47], ⟨346, true, (123519/1000000)⟩⟩]
def state21 : List Endpoint := [⟨346, true, (123519/1000000)⟩, ⟨47, true, (5579/50000)⟩, ⟨126, true, (66283/500000)⟩, ⟨569, true, (161497/500000)⟩, ⟨469, true, (352361/1000000)⟩, ⟨146, true, (352361/1000000)⟩, ⟨15, true, (10161/31250)⟩, ⟨37, true, (323331/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨346, true, (123519/1000000)⟩, ⟨47, true, (5579/50000)⟩, ⟨126, true, (66283/500000)⟩, ⟨569, true, (161497/500000)⟩, ⟨469, true, (352361/1000000)⟩, ⟨146, true, (352361/1000000)⟩, ⟨15, true, (10161/31250)⟩, ⟨37, true, (323331/1000000)⟩, ⟨13, true, (350631/1000000)⟩, ⟨18, true, (203791/1000000)⟩, ⟨17, true, (8697/62500)⟩, ⟨579, true, (122077/1000000)⟩, ⟨16, true, (164631/1000000)⟩, ⟨248, true, (324989/1000000)⟩, ⟨468, true, (138989/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 25, 32, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 11, [44, 28, 41, 35, 7, 31, 22], ⟨357, true, (43119/250000)⟩⟩, ⟨.polynomial 25, [48, 15, 10, 38, 46, 6, 20], ⟨46, true, (38777/250000)⟩⟩, ⟨.polynomial 26, [8, 26, 14, 13, 17, 27, 18], ⟨79, true, (19697/200000)⟩⟩, ⟨.polynomial 13, [4, 13, 31], ⟨14, true, (85933/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [27, 4, 2, 47, 45, 3, 34], ⟨567, true, (53959/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [27, 33, 15, 6, 51, 42, 7], ⟨267, true, (98863/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [27, 17, 3, 47, 4, 24, 10], ⟨467, true, (41591/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [27, 7, 44, 46, 54, 15, 3], ⟨16, true, (82317/500000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (82317/500000)⟩, ⟨467, true, (41591/250000)⟩, ⟨267, true, (98863/1000000)⟩, ⟨567, true, (53959/500000)⟩, ⟨14, true, (85933/250000)⟩, ⟨79, true, (19697/200000)⟩, ⟨46, true, (38777/250000)⟩, ⟨357, true, (43119/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨16, true, (82317/500000)⟩, ⟨467, true, (41591/250000)⟩, ⟨267, true, (98863/1000000)⟩, ⟨567, true, (53959/500000)⟩, ⟨569, true, (161497/500000)⟩, ⟨248, true, (324989/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 11, 21, 25, 31, 32, 34, 35, 36, 37, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 56] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 9, 1, 11, 12, 10, 4], ⟨579, true, (61039/500000)⟩⟩, ⟨.polynomial 16, [24, 1, 15], ⟨13, true, (175317/500000)⟩⟩, ⟨.polynomial 30, [21, 4, 15], ⟨237, true, (284863/1000000)⟩⟩, ⟨.polynomial 20, [14, 4, 12], ⟨146, true, (88091/250000)⟩⟩, ⟨.polynomial 22, [7, 3, 12], ⟨569, true, (80749/250000)⟩⟩, ⟨.polynomial 29, [23, 28, 1, 29, 22, 3, 12], ⟨126, true, (132567/1000000)⟩⟩, ⟨.polynomial 31, [25, 0, 20], ⟨123, true, (318567/1000000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (318567/1000000)⟩, ⟨126, true, (132567/1000000)⟩, ⟨569, true, (80749/250000)⟩, ⟨146, true, (88091/250000)⟩, ⟨237, true, (284863/1000000)⟩, ⟨13, true, (175317/500000)⟩, ⟨579, true, (61039/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-318567/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-324989/1000000),[])]
def factor2 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-80749/250000),[])]
def factor3 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-284863/1000000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-98863/1000000),[])]
def factor6 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation10
def factor10 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor11 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state23, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨123, true, (318567/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((318567/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (324989/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((324989/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (80749/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((80749/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (284863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((284863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (98863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((98863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation10.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation10.rel.index facts true).getD [] = (CoordinateRelation10.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.rel.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation24.terms (by simpa [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((12381/100000),(117301/250000)), ((123607/1000000),(57839/125000)), ((566061/1000000),(87473/100000)), ((106259/200000),(87473/100000)), ((132777/250000),(87473/100000)), ((106259/200000),(87619/100000)), ((88463/250000),(645001/1000000)), ((12381/100000),(199459/500000)), ((216583/1000000),(8629/15625)), ((446889/1000000),(783003/1000000)), ((73771/100000),1), ((66353/500000),(504287/1000000)), ((123607/1000000),(253233/500000)), ((351799/500000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(102583/200000)), ((529671/1000000),(220/251)), ((30893/62500),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((32931/125000),(161721/250000)), ((31/251),(514461/1000000)), ((210799/1000000),(110777/200000)), ((440409/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(31607/62500)), ((31/251),(101597/200000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(513039/1000000)⟩, ⟨1,3,true,(30893/62500)⟩, ⟨1,11,false,(31607/62500)⟩, ⟨2,12,false,(101597/200000)⟩, ⟨3,1,false,(102583/200000)⟩, ⟨4,8,true,(210799/1000000)⟩, ⟨5,6,true,(32931/125000)⟩, ⟨6,9,true,(440409/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(232729/500000)), ((22613/40000),(437551/500000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(200109/500000)), ((210799/1000000),(110777/200000)), ((440409/1000000),(156699/200000)), ((184209/250000),1), ((8243/62500),(31607/62500)), ((31/251),(101597/200000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(200109/500000)⟩, ⟨8,1,false,(232729/500000)⟩, ⟨8,6,true,(88279/250000)⟩, ⟨9,2,true,(22613/40000)⟩, ⟨10,3,true,(529671/1000000)⟩, ⟨11,11,true,(8243/62500)⟩, ⟨12,2,false,(437551/500000)⟩, ⟨12,10,true,(184209/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(470329/1000000)), ((31/251),(231817/500000)), ((22613/40000),(437551/500000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((176673/500000),(322729/500000)), ((15467/125000),(50021/125000)), ((13519/62500),(110777/200000)), ((222957/500000),(156699/200000)), ((184209/250000),1), ((8243/62500),(31607/62500)), ((31/251),(507889/1000000)), ((702049/1000000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(15467/125000)⟩, ⟨2,12,false,(507889/1000000)⟩, ⟨14,6,false,(322729/500000)⟩, ⟨4,8,true,(13519/62500)⟩, ⟨6,9,true,(222957/500000)⟩, ⟨7,7,false,(50021/125000)⟩, ⟨8,1,false,(231817/500000)⟩, ⟨8,6,true,(176673/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15467/125000),(470329/1000000)), ((123583/1000000),(231817/500000)), ((113111/200000),(437551/500000)), ((529671/1000000),(437551/500000)), ((529671/1000000),(437551/500000)), ((529671/1000000),(109533/125000)), ((176673/500000),(322729/500000)), ((15467/125000),(50021/125000)), ((13519/62500),(110777/200000)), ((222957/500000),(156699/200000)), ((184209/250000),1), ((8243/62500),(31607/62500)), ((123583/1000000),(507889/1000000)), ((702049/1000000),1)]
def cutGroup3 : List Cut := [⟨15,4,false,(437551/500000)⟩, ⟨16,0,true,(15467/125000)⟩, ⟨17,3,false,(109533/125000)⟩, ⟨18,5,false,(109533/125000)⟩, ⟨19,12,true,(123583/1000000)⟩, ⟨20,1,true,(123583/1000000)⟩, ⟨9,2,true,(113111/200000)⟩, ⟨21,3,false,(437551/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123749/1000000),(469443/1000000)), ((123583/1000000),(231817/500000)), ((113111/200000),(437551/500000)), ((132777/250000),(437551/500000)), ((529853/1000000),(437551/500000)), ((132777/250000),(109533/125000)), ((176673/500000),(322729/500000)), ((15467/125000),(50021/125000)), ((13519/62500),(110777/200000)), ((222957/500000),(156699/200000)), ((184209/250000),1), ((66353/500000),(504287/1000000)), ((123583/1000000),(507889/1000000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨22,5,true,(530557/1000000)⟩, ⟨23,0,false,(469443/1000000)⟩, ⟨23,4,true,(529853/1000000)⟩, ⟨10,3,true,(132777/250000)⟩, ⟨24,5,true,(132777/250000)⟩, ⟨25,0,true,(123749/1000000)⟩, ⟨11,11,true,(66353/500000)⟩, ⟨1,11,false,(504287/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123749/1000000),(469443/1000000)), ((123583/1000000),(231817/500000)), ((113111/200000),(87473/100000)), ((132777/250000),(437551/500000)), ((529853/1000000),(437551/500000)), ((132777/250000),(876251/1000000)), ((176673/500000),(645001/1000000)), ((12381/100000),(50021/125000)), ((216583/1000000),(110777/200000)), ((222957/500000),(156699/200000)), ((73771/100000),1), ((66353/500000),(504287/1000000)), ((123583/1000000),(253233/500000)), ((351799/500000),1)]
def cutGroup5 : List Cut := [⟨12,2,false,(87473/100000)⟩, ⟨12,10,true,(73771/100000)⟩, ⟨26,5,false,(876251/1000000)⟩, ⟨26,13,true,(351799/500000)⟩, ⟨13,7,true,(12381/100000)⟩, ⟨2,12,false,(253233/500000)⟩, ⟨14,6,false,(645001/1000000)⟩, ⟨4,8,true,(216583/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12381/100000),(469443/1000000)), ((123583/1000000),(57839/125000)), ((113111/200000),(87473/100000)), ((132777/250000),(437551/500000)), ((529853/1000000),(87473/100000)), ((132777/250000),(876251/1000000)), ((88463/250000),(645001/1000000)), ((12381/100000),(199459/500000)), ((216583/1000000),(8629/15625)), ((446889/1000000),(783003/1000000)), ((73771/100000),1), ((66353/500000),(504287/1000000)), ((123583/1000000),(253233/500000)), ((351799/500000),1)]
def cutGroup6 : List Cut := [⟨27,9,false,(783003/1000000)⟩, ⟨6,8,false,(8629/15625)⟩, ⟨6,9,true,(446889/1000000)⟩, ⟨7,7,false,(199459/500000)⟩, ⟨8,1,false,(57839/125000)⟩, ⟨8,6,true,(88463/250000)⟩, ⟨15,4,false,(87473/100000)⟩, ⟨16,0,true,(12381/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12381/100000),(117301/250000)), ((123607/1000000),(57839/125000)), ((566061/1000000),(87473/100000)), ((106259/200000),(87473/100000)), ((132777/250000),(87473/100000)), ((132777/250000),(87619/100000)), ((88463/250000),(645001/1000000)), ((12381/100000),(199459/500000)), ((216583/1000000),(8629/15625)), ((446889/1000000),(783003/1000000)), ((73771/100000),1), ((66353/500000),(504287/1000000)), ((123607/1000000),(253233/500000)), ((351799/500000),1)]
def cutGroup7 : List Cut := [⟨18,5,false,(87619/100000)⟩, ⟨19,12,true,(123607/1000000)⟩, ⟨20,1,true,(123607/1000000)⟩, ⟨9,2,true,(566061/1000000)⟩, ⟨21,3,false,(87473/100000)⟩, ⟨21,4,true,(132777/250000)⟩, ⟨23,0,false,(117301/250000)⟩, ⟨10,3,true,(106259/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨24,5,true,(106259/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state23, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  exact coordinate_bounds p hbox hs hstate23


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-41051004991/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8228286881/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((325701541/7812500000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-16698251607/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((4437432771/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7284219663/125000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-132377/1000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15531600009/125000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((6175902023/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-13245240341/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨489, false, (170790426933/250000000000)⟩, ⟨148, false, (3712034717/5000000000)⟩, ⟨359, false, (751123/1000000)⟩, ⟨135, false, (87473/100000)⟩, ⟨128, false, (830220185879/1000000000000)⟩, ⟨258, false, (411157586147/500000000000)⟩, ⟨249, false, (876393/1000000)⟩, ⟨248, false, (81288079929/125000000000)⟩, ⟨124, false, (43800476689/50000000000)⟩, ⟨123, false, (65812646137/100000000000)⟩, ⟨234, false, (65702982179/100000000000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨15, false, (3290646787/5000000000)⟩, ⟨14, false, (37619/50000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨13, false, (3290646787/5000000000)⟩, ⟨35, false, (87473/100000)⟩, ⟨34, false, (41196487899/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (36107066703/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1557317721/12500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (53543553093/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106259/200000)⟩, ⟨345, true, (12527/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨245, true, (8844174743/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (31355947869/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (8803512101/50000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (137415228147/250000000000)⟩, ⟨34, true, (70894273317/200000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17405969881/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (170790426933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((170790426933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (3712034717/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((3712034717/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (751123/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((751123/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (87473/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((87473/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (830220185879/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((830220185879/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (411157586147/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((411157586147/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876393/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876393/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (81288079929/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((81288079929/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43800476689/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43800476689/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (65812646137/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((65812646137/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (65702982179/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((65702982179/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (65812646137/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((65812646137/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (3290646787/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((3290646787/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (37619/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((37619/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (49989215259/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((49989215259/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (3290646787/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((3290646787/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (87473/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((87473/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (41196487899/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((41196487899/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (36107066703/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-36107066703/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1557317721/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1557317721/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (53543553093/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-53543553093/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (106259/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-106259/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (12527/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-12527/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (106259/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-106259/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (8844174743/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-8844174743/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (31355947869/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-31355947869/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (8803512101/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-8803512101/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (137415228147/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-137415228147/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (70894273317/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-70894273317/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (17405969881/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-17405969881/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 4 1 6 7 9
def clause : Clause := [[(1,[167, 249]), (-1,[679, 124]), (-1,[179, 246]), (-1,[169, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (-1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 49, 59, 53, 14], ⟨56, true, (160593/1000000)⟩⟩, ⟨.polynomial 1, [68, 43, 65, 45, 5], ⟨24, true, (209797/1000000)⟩⟩, ⟨.polynomial 2, [63, 39, 59, 41, 19], ⟨358, true, (104461/1000000)⟩⟩, ⟨.polynomial 3, [65, 38, 62, 41, 18], ⟨346, true, (125167/1000000)⟩⟩, ⟨.polynomial 4, [64, 41, 61, 42, 21], ⟨138, true, (211399/1000000)⟩⟩, ⟨.polynomial 5, [66, 40, 64, 41, 20], ⟨356, true, (76667/500000)⟩⟩, ⟨.polynomial 6, [50, 65, 35, 75, 49, 66, 23], ⟨126, true, (15369/125000)⟩⟩, ⟨.polynomial 7, [46, 58, 39, 65, 45, 61, 10], ⟨47, true, (54771/500000)⟩⟩]
def state0 : List Endpoint := [⟨47, true, (54771/500000)⟩, ⟨126, true, (15369/125000)⟩, ⟨356, true, (76667/500000)⟩, ⟨138, true, (211399/1000000)⟩, ⟨346, true, (125167/1000000)⟩, ⟨358, true, (104461/1000000)⟩, ⟨24, true, (209797/1000000)⟩, ⟨56, true, (160593/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 51, 43, 6, 67, 52, 18], ⟨16, true, (14439/100000)⟩⟩, ⟨.polynomial 9, [44, 51, 42, 53, 4, 52, 19], ⟨168, true, (18077/125000)⟩⟩, ⟨.polynomial 10, [49, 76, 66, 57, 71, 53, 27], ⟨256, true, (19211/200000)⟩⟩, ⟨.polynomial 11, [9, 46, 54, 71, 77, 49, 20], ⟨46, true, (144149/1000000)⟩⟩, ⟨.polynomial 12, [55, 7, 52, 50, 54, 47, 21], ⟨468, true, (231/1600)⟩⟩, ⟨.polynomial 13, [2, 8, 53, 49, 54, 48, 22], ⟨568, true, (72971/500000)⟩⟩, ⟨.polynomial 14, [75, 42, 68, 52, 72, 46, 27], ⟨357, true, (179813/1000000)⟩⟩, ⟨.polynomial 15, [74, 3, 11], ⟨34, true, (90579/250000)⟩⟩]
def state1 : List Endpoint := [⟨34, true, (90579/250000)⟩, ⟨357, true, (179813/1000000)⟩, ⟨568, true, (72971/500000)⟩, ⟨468, true, (231/1600)⟩, ⟨46, true, (144149/1000000)⟩, ⟨256, true, (19211/200000)⟩, ⟨168, true, (18077/125000)⟩, ⟨16, true, (14439/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 7, 51], ⟨13, true, (33039/100000)⟩⟩, ⟨.polynomial 17, [9, 68, 45], ⟨14, true, (147771/500000)⟩⟩, ⟨.polynomial 18, [61, 58, 5], ⟨248, true, (2643/8000)⟩⟩, ⟨.polynomial 19, [8, 59, 5], ⟨258, true, (334997/1000000)⟩⟩, ⟨.polynomial 20, [13, 60, 10], ⟨128, true, (45071/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [37, 15, 20, 80, 32, 23], ⟨569, false, (163741/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [37, 57, 13, 81, 6, 60], ⟨346, true, (5051/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [38, 58, 14, 82, 79, 62, 55], ⟨456, true, (13201/100000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (13201/100000)⟩, ⟨346, true, (5051/40000)⟩, ⟨569, false, (163741/250000)⟩, ⟨128, true, (45071/125000)⟩, ⟨258, true, (334997/1000000)⟩, ⟨248, true, (2643/8000)⟩, ⟨14, true, (147771/500000)⟩, ⟨13, true, (33039/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [39, 59, 15, 83, 36, 27], ⟨156, false, (144103/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [40, 60, 16, 84, 78, 22, 49], ⟨568, true, (32013/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [40, 59, 75, 85, 80, 11, 47], ⟨567, true, (2183/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [40, 55, 78, 19, 79, 57, 50], ⟨579, true, (115991/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 53, 79, 82, 94, 17, 21], ⟨267, true, (1526/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [41, 54, 80, 83, 78, 3, 19], ⟨678, true, (10977/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [41, 2, 78, 84, 18, 6, 57], ⟨467, true, (3873/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 8, 74, 78, 99, 92, 87], ⟨56, true, (227509/1000000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (227509/1000000)⟩, ⟨467, true, (3873/25000)⟩, ⟨678, true, (10977/100000)⟩, ⟨267, true, (1526/15625)⟩, ⟨579, true, (115991/1000000)⟩, ⟨567, true, (2183/20000)⟩, ⟨568, true, (32013/200000)⟩, ⟨156, false, (144103/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [42, 9, 75, 79, 99, 15, 14], ⟨16, true, (15527/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 10, 76, 80, 98, 91, 25], ⟨67, true, (121669/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [43, 69, 27, 81, 79, 73, 66], ⟨456, true, (132103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [44, 70, 28, 82, 15, 32, 59], ⟨568, true, (32619/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [43, 23, 76, 79, 80, 15], ⟨126, true, (25509/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [44, 24, 77, 80, 45, 38], ⟨146, false, (365813/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,9, true⟩, [45, 25, 78, 81, 44, 38], ⟨469, false, (723427/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 59, 8, 67, 69, 62, 61], ⟨579, true, (116643/1000000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (116643/1000000)⟩, ⟨469, false, (723427/1000000)⟩, ⟨146, false, (365813/500000)⟩, ⟨126, true, (25509/200000)⟩, ⟨568, true, (32619/200000)⟩, ⟨456, true, (132103/1000000)⟩, ⟨67, true, (121669/1000000)⟩, ⟨16, true, (15527/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨579, true, (116643/1000000)⟩, ⟨469, false, (723427/1000000)⟩, ⟨146, false, (365813/500000)⟩, ⟨126, true, (25509/200000)⟩, ⟨568, true, (32619/200000)⟩, ⟨456, true, (132103/1000000)⟩, ⟨67, true, (121669/1000000)⟩, ⟨16, true, (15527/100000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨467, true, (3873/25000)⟩, ⟨678, true, (10977/100000)⟩, ⟨267, true, (1526/15625)⟩, ⟨567, true, (2183/20000)⟩, ⟨156, false, (144103/200000)⟩, ⟨569, false, (163741/250000)⟩, ⟨248, true, (2643/8000)⟩, ⟨256, true, (19211/200000)⟩, ⟨168, true, (18077/125000)⟩, ⟨47, true, (54771/500000)⟩, ⟨356, true, (76667/500000)⟩, ⟨358, true, (104461/1000000)⟩, ⟨24, true, (209797/1000000)⟩, ⟨135, false, (87473/100000)⟩, ⟨128, false, (830220185879/1000000000000)⟩, ⟨258, false, (411157586147/500000000000)⟩, ⟨249, false, (876393/1000000)⟩, ⟨124, false, (43800476689/50000000000)⟩, ⟨123, false, (65812646137/100000000000)⟩, ⟨234, false, (65702982179/100000000000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨15, false, (3290646787/5000000000)⟩, ⟨14, false, (37619/50000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨35, false, (87473/100000)⟩, ⟨34, false, (41196487899/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (36107066703/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1557317721/12500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (53543553093/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106259/200000)⟩, ⟨345, true, (12527/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨245, true, (8844174743/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (31355947869/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137415228147/250000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17405969881/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 21, 29, 30, 32, 34, 37, 38, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 89, 90, 93, 94, 95, 97, 99, 101, 103, 104, 106, 107, 108, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [1, 35, 41, 9, 21, 69, 67], ⟨27, true, (54007/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [15, 36, 1, 13, 64, 8, 61], ⟨17, true, (261/2000)⟩⟩, ⟨.polynomial 21, [67, 9, 50], ⟨13, true, (34127/100000)⟩⟩, ⟨.polynomial 22, [68, 9, 50], ⟨37, true, (307669/1000000)⟩⟩, ⟨.polynomial 23, [22, 2, 46], ⟨14, true, (166521/500000)⟩⟩, ⟨.polynomial 24, [67, 3, 45], ⟨15, true, (633/2000)⟩⟩, ⟨.polynomial 25, [22, 59, 10], ⟨258, true, (7043/20000)⟩⟩, ⟨.polynomial 26, [10, 60, 24], ⟨128, true, (365161/1000000)⟩⟩]
def state5 : List Endpoint := [⟨128, true, (365161/1000000)⟩, ⟨258, true, (7043/20000)⟩, ⟨15, true, (633/2000)⟩, ⟨14, true, (166521/500000)⟩, ⟨37, true, (307669/1000000)⟩, ⟨13, true, (34127/100000)⟩, ⟨17, true, (261/2000)⟩, ⟨27, true, (54007/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 27, [19, 61, 18], ⟨278, true, (150217/500000)⟩⟩, ⟨.polynomial 28, [51, 18, 46], ⟨146, true, (8523/25000)⟩⟩, ⟨.polynomial 29, [19, 51, 45], ⟨469, true, (8523/25000)⟩⟩, ⟨.polynomial 30, [23, 11, 46], ⟨569, true, (318793/1000000)⟩⟩, ⟨.polynomial 31, [9, 73, 76, 6, 45], ⟨18, true, (111641/500000)⟩⟩, ⟨.polynomial 1, [83, 28, 81, 68, 36], ⟨24, true, (3368/15625)⟩⟩, ⟨.polynomial 4, [11, 64, 78, 65, 48], ⟨138, true, (54607/250000)⟩⟩, ⟨.polynomial 32, [12, 53, 75, 64, 45], ⟨139, true, (61943/500000)⟩⟩]
def state6 : List Endpoint := [⟨139, true, (61943/500000)⟩, ⟨138, true, (54607/250000)⟩, ⟨24, true, (3368/15625)⟩, ⟨18, true, (111641/500000)⟩, ⟨569, true, (318793/1000000)⟩, ⟨469, true, (8523/25000)⟩, ⟨146, true, (8523/25000)⟩, ⟨278, true, (150217/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [31, 55, 8, 60, 40], ⟨148, true, (157349/1000000)⟩⟩, ⟨.polynomial 34, [73, 82, 22, 89, 71, 83, 51], ⟨256, true, (48459/500000)⟩⟩, ⟨.polynomial 6, [73, 83, 8, 90, 72, 15, 52], ⟨126, true, (13697/100000)⟩⟩, ⟨.polynomial 7, [71, 17, 64, 15, 70, 81, 41], ⟨47, true, (23799/200000)⟩⟩, ⟨.polynomial 35, [71, 73, 10, 77, 68, 35, 43], ⟨346, true, (16839/125000)⟩⟩, ⟨.polynomial 12, [75, 6, 74, 72, 36, 69, 48], ⟨468, true, (38157/250000)⟩⟩, ⟨.polynomial 36, [93, 64, 84, 77, 21, 67, 53], ⟨257, true, (105073/1000000)⟩⟩, ⟨.polynomial 14, [89, 65, 85, 74, 19, 68, 54], ⟨357, true, (2307/12500)⟩⟩]
def state7 : List Endpoint := [⟨357, true, (2307/12500)⟩, ⟨257, true, (105073/1000000)⟩, ⟨468, true, (38157/250000)⟩, ⟨346, true, (16839/125000)⟩, ⟨47, true, (23799/200000)⟩, ⟨126, true, (13697/100000)⟩, ⟨256, true, (48459/500000)⟩, ⟨148, true, (157349/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [1, 7, 15, 69, 17, 66, 50], ⟨578, true, (49493/500000)⟩⟩, ⟨.polynomial 38, [95, 3, 12, 79, 93, 15, 48], ⟨46, true, (39169/250000)⟩⟩, ⟨.polynomial 39, [77, 85, 21, 72, 23, 4, 60], ⟨168, true, (160779/1000000)⟩⟩, ⟨.polynomial 40, [21, 62, 34, 27, 35, 63, 40], ⟨79, true, (47677/500000)⟩⟩, ⟨.polynomial 17, [8, 26, 70], ⟨14, true, (68499/200000)⟩⟩, ⟨.polynomial 41, [91, 1, 29], ⟨59, true, (304997/1000000)⟩⟩, ⟨.polynomial 18, [84, 83, 8], ⟨248, true, (84657/250000)⟩⟩, ⟨.polynomial 19, [13, 84, 35], ⟨258, true, (353013/1000000)⟩⟩]
def state8 : List Endpoint := [⟨258, true, (353013/1000000)⟩, ⟨248, true, (84657/250000)⟩, ⟨59, true, (304997/1000000)⟩, ⟨14, true, (68499/200000)⟩, ⟨79, true, (47677/500000)⟩, ⟨168, true, (160779/1000000)⟩, ⟨46, true, (39169/250000)⟩, ⟨578, true, (49493/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [13, 85, 5], ⟨128, true, (390749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 52, 41, 98, 93, 17, 71], ⟨169, true, (101033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [66, 80, 93, 99, 96, 10, 9], ⟨567, true, (111147/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 77, 33, 15, 5, 78, 73], ⟨579, true, (29801/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 76, 34, 98, 22, 92, 91], ⟨247, true, (232429/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [67, 77, 35, 99, 105, 5, 4], ⟨278, true, (309467/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [67, 2, 10, 100, 12, 43, 27], ⟨467, true, (166061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [67, 18, 93, 97, 109, 36, 10], ⟨16, true, (2554/15625)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (2554/15625)⟩, ⟨467, true, (166061/1000000)⟩, ⟨278, true, (309467/1000000)⟩, ⟨247, true, (232429/1000000)⟩, ⟨579, true, (29801/250000)⟩, ⟨567, true, (111147/1000000)⟩, ⟨169, true, (101033/1000000)⟩, ⟨128, true, (390749/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨16, true, (2554/15625)⟩, ⟨467, true, (166061/1000000)⟩, ⟨278, true, (309467/1000000)⟩, ⟨247, true, (232429/1000000)⟩, ⟨567, true, (111147/1000000)⟩, ⟨169, true, (101033/1000000)⟩, ⟨128, true, (390749/1000000)⟩, ⟨258, true, (353013/1000000)⟩, ⟨248, true, (84657/250000)⟩, ⟨346, true, (16839/125000)⟩, ⟨47, true, (23799/200000)⟩, ⟨126, true, (13697/100000)⟩, ⟨256, true, (48459/500000)⟩, ⟨24, true, (3368/15625)⟩, ⟨569, true, (318793/1000000)⟩, ⟨15, true, (633/2000)⟩, ⟨37, true, (307669/1000000)⟩, ⟨27, true, (54007/500000)⟩, ⟨469, false, (723427/1000000)⟩, ⟨146, false, (365813/500000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨156, false, (144103/200000)⟩, ⟨569, false, (163741/250000)⟩, ⟨356, true, (76667/500000)⟩, ⟨358, true, (104461/1000000)⟩, ⟨135, false, (87473/100000)⟩, ⟨128, false, (830220185879/1000000000000)⟩, ⟨258, false, (411157586147/500000000000)⟩, ⟨249, false, (876393/1000000)⟩, ⟨124, false, (43800476689/50000000000)⟩, ⟨123, false, (65812646137/100000000000)⟩, ⟨234, false, (65702982179/100000000000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨15, false, (3290646787/5000000000)⟩, ⟨14, false, (37619/50000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨35, false, (87473/100000)⟩, ⟨34, false, (41196487899/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (36107066703/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1557317721/12500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (53543553093/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106259/200000)⟩, ⟨345, true, (12527/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨245, true, (8844174743/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (31355947869/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137415228147/250000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17405969881/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 8, 9, 19, 20, 21, 22, 26, 28, 34, 36, 39, 41, 42, 48, 53, 54, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [31, 9, 57, 61, 17, 16, 10], ⟨67, true, (34457/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [31, 52, 12, 62, 60, 56, 49], ⟨456, true, (66059/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [32, 53, 13, 63, 9, 26, 44], ⟨568, true, (4141/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 43, 4, 48, 49, 44, 17], ⟨579, true, (121701/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [22, 42, 48, 5, 17, 75, 73], ⟨27, true, (54377/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [27, 43, 1, 9, 20, 5, 68], ⟨17, true, (68913/500000)⟩⟩, ⟨.polynomial 21, [73, 6, 57], ⟨13, true, (21841/62500)⟩⟩, ⟨.polynomial 22, [74, 6, 57], ⟨37, true, (80957/250000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (80957/250000)⟩, ⟨13, true, (21841/62500)⟩, ⟨17, true, (68913/500000)⟩, ⟨27, true, (54377/500000)⟩, ⟨579, true, (121701/1000000)⟩, ⟨568, true, (4141/25000)⟩, ⟨456, true, (66059/500000)⟩, ⟨67, true, (34457/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [18, 2, 53], ⟨14, true, (349821/1000000)⟩⟩, ⟨.polynomial 24, [74, 3, 52], ⟨15, true, (161913/500000)⟩⟩, ⟨.polynomial 25, [22, 66, 7], ⟨258, true, (177779/500000)⟩⟩, ⟨.polynomial 28, [56, 12, 51], ⟨146, true, (352061/1000000)⟩⟩, ⟨.polynomial 29, [13, 56, 50], ⟨469, true, (352061/1000000)⟩⟩, ⟨.polynomial 30, [17, 9, 51], ⟨569, true, (40731/125000)⟩⟩, ⟨.polynomial 31, [7, 78, 80, 4, 50], ⟨18, true, (228553/1000000)⟩⟩, ⟨.polynomial 1, [87, 23, 85, 73, 41], ⟨24, true, (216477/1000000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (216477/1000000)⟩, ⟨18, true, (228553/1000000)⟩, ⟨569, true, (40731/125000)⟩, ⟨469, true, (352061/1000000)⟩, ⟨146, true, (352061/1000000)⟩, ⟨258, true, (177779/500000)⟩, ⟨15, true, (161913/500000)⟩, ⟨14, true, (349821/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [9, 69, 82, 70, 53], ⟨138, true, (27419/125000)⟩⟩, ⟨.polynomial 32, [10, 58, 80, 69, 50], ⟨139, true, (125043/1000000)⟩⟩, ⟨.polynomial 33, [26, 60, 24, 65, 45], ⟨148, true, (81571/500000)⟩⟩, ⟨.polynomial 34, [78, 86, 17, 93, 76, 87, 56], ⟨256, true, (2423/25000)⟩⟩, ⟨.polynomial 6, [78, 87, 8, 94, 77, 13, 57], ⟨126, true, (8697/62500)⟩⟩, ⟨.polynomial 7, [76, 15, 69, 13, 75, 86, 46], ⟨47, true, (61173/500000)⟩⟩, ⟨.polynomial 42, [60, 80, 61, 79, 27, 25, 50], ⟨167, true, (93043/1000000)⟩⟩, ⟨.polynomial 35, [77, 79, 11, 83, 74, 31, 49], ⟨346, true, (34221/250000)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (34221/250000)⟩, ⟨167, true, (93043/1000000)⟩, ⟨47, true, (61173/500000)⟩, ⟨126, true, (8697/62500)⟩, ⟨256, true, (2423/25000)⟩, ⟨148, true, (81571/500000)⟩, ⟨139, true, (125043/1000000)⟩, ⟨138, true, (27419/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [81, 7, 80, 78, 32, 75, 54], ⟨468, true, (6157/40000)⟩⟩, ⟨.polynomial 36, [98, 70, 90, 83, 20, 73, 59], ⟨257, true, (21039/200000)⟩⟩, ⟨.polynomial 14, [94, 71, 91, 80, 18, 74, 60], ⟨357, true, (46809/250000)⟩⟩, ⟨.polynomial 37, [1, 8, 29, 75, 16, 72, 56], ⟨578, true, (2027/20000)⟩⟩, ⟨.polynomial 38, [100, 3, 13, 85, 98, 16, 54], ⟨46, true, (40289/250000)⟩⟩, ⟨.polynomial 39, [83, 91, 20, 78, 22, 4, 66], ⟨168, true, (164739/1000000)⟩⟩, ⟨.polynomial 40, [20, 68, 30, 26, 50, 69, 51], ⟨79, true, (24693/250000)⟩⟩, ⟨.polynomial 17, [9, 25, 76], ⟨14, true, (88293/250000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (88293/250000)⟩, ⟨79, true, (24693/250000)⟩, ⟨168, true, (164739/1000000)⟩, ⟨46, true, (40289/250000)⟩, ⟨578, true, (2027/20000)⟩, ⟨357, true, (46809/250000)⟩, ⟨257, true, (21039/200000)⟩, ⟨468, true, (6157/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [89, 88, 7], ⟨248, true, (13597/40000)⟩⟩, ⟨.polynomial 19, [13, 89, 30], ⟨258, true, (8889/25000)⟩⟩, ⟨.polynomial 20, [13, 90, 4], ⟨128, true, (396891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 58, 55, 102, 98, 17, 76], ⟨169, true, (50667/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [71, 85, 98, 103, 101, 9, 8], ⟨567, true, (22417/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [71, 82, 31, 15, 108, 94, 16], ⟨267, true, (12563/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [71, 81, 32, 103, 22, 97, 96], ⟨247, true, (2907/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [72, 82, 33, 104, 101, 36, 9], ⟨678, true, (118349/1000000)⟩⟩]
def state14 : List Endpoint := [⟨678, true, (118349/1000000)⟩, ⟨247, true, (2907/12500)⟩, ⟨267, true, (12563/125000)⟩, ⟨567, true, (22417/200000)⟩, ⟨169, true, (50667/500000)⟩, ⟨128, true, (396891/1000000)⟩, ⟨258, true, (8889/25000)⟩, ⟨248, true, (13597/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨678, true, (118349/1000000)⟩, ⟨247, true, (2907/12500)⟩, ⟨267, true, (12563/125000)⟩, ⟨567, true, (22417/200000)⟩, ⟨169, true, (50667/500000)⟩, ⟨128, true, (396891/1000000)⟩, ⟨258, true, (8889/25000)⟩, ⟨248, true, (13597/40000)⟩, ⟨14, true, (88293/250000)⟩, ⟨79, true, (24693/250000)⟩, ⟨46, true, (40289/250000)⟩, ⟨346, true, (34221/250000)⟩, ⟨167, true, (93043/1000000)⟩, ⟨47, true, (61173/500000)⟩, ⟨126, true, (8697/62500)⟩, ⟨256, true, (2423/25000)⟩, ⟨24, true, (216477/1000000)⟩, ⟨569, true, (40731/125000)⟩, ⟨469, true, (352061/1000000)⟩, ⟨15, true, (161913/500000)⟩, ⟨37, true, (80957/250000)⟩, ⟨13, true, (21841/62500)⟩, ⟨27, true, (54377/500000)⟩, ⟨579, true, (121701/1000000)⟩, ⟨456, true, (66059/500000)⟩, ⟨469, false, (723427/1000000)⟩, ⟨146, false, (365813/500000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨156, false, (144103/200000)⟩, ⟨569, false, (163741/250000)⟩, ⟨356, true, (76667/500000)⟩, ⟨358, true, (104461/1000000)⟩, ⟨135, false, (87473/100000)⟩, ⟨128, false, (830220185879/1000000000000)⟩, ⟨258, false, (411157586147/500000000000)⟩, ⟨249, false, (876393/1000000)⟩, ⟨124, false, (43800476689/50000000000)⟩, ⟨123, false, (65812646137/100000000000)⟩, ⟨234, false, (65702982179/100000000000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨15, false, (3290646787/5000000000)⟩, ⟨14, false, (37619/50000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨35, false, (87473/100000)⟩, ⟨34, false, (41196487899/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (36107066703/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1557317721/12500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (53543553093/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106259/200000)⟩, ⟨345, true, (12527/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨245, true, (8844174743/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (31355947869/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137415228147/250000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17405969881/100000000000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 17, 18, 19, 20, 24, 26, 27, 30, 32, 33, 35, 36, 38, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [39, 23, 9, 71, 10, 24, 18], ⟨467, true, (168567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 12, 64, 68, 79, 22, 9], ⟨16, true, (83063/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 13, 65, 69, 24, 22, 15], ⟨67, true, (441/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [40, 60, 17, 70, 68, 64, 57], ⟨456, true, (3303/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [41, 61, 18, 71, 10, 35, 52], ⟨568, true, (83/500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [31, 17, 4, 56, 57, 52, 22], ⟨579, true, (61299/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [31, 51, 56, 5, 22, 83, 81], ⟨27, true, (108873/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [36, 52, 1, 10, 26, 5, 76], ⟨17, true, (139463/1000000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (139463/1000000)⟩, ⟨27, true, (108873/1000000)⟩, ⟨579, true, (61299/500000)⟩, ⟨568, true, (83/500)⟩, ⟨456, true, (3303/25000)⟩, ⟨67, true, (441/3125)⟩, ⟨16, true, (83063/500000)⟩, ⟨467, true, (168567/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [81, 6, 65], ⟨13, true, (176063/500000)⟩⟩, ⟨.polynomial 22, [82, 6, 65], ⟨37, true, (4089/12500)⟩⟩, ⟨.polynomial 23, [23, 2, 61], ⟨14, true, (354809/1000000)⟩⟩, ⟨.polynomial 24, [82, 3, 60], ⟨15, true, (325463/1000000)⟩⟩, ⟨.polynomial 25, [27, 74, 7], ⟨258, true, (4449/12500)⟩⟩, ⟨.polynomial 27, [15, 75, 13], ⟨278, true, (311853/1000000)⟩⟩, ⟨.polynomial 28, [65, 13, 26], ⟨146, true, (35461/100000)⟩⟩, ⟨.polynomial 29, [14, 65, 60], ⟨469, true, (354567/1000000)⟩⟩]
def state16 : List Endpoint := [⟨469, true, (354567/1000000)⟩, ⟨146, true, (35461/100000)⟩, ⟨278, true, (311853/1000000)⟩, ⟨258, true, (4449/12500)⟩, ⟨15, true, (325463/1000000)⟩, ⟨14, true, (354809/1000000)⟩, ⟨37, true, (4089/12500)⟩, ⟨13, true, (176063/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 30, [19, 10, 61], ⟨569, true, (327683/1000000)⟩⟩, ⟨.polynomial 31, [8, 87, 89, 5, 60], ⟨18, true, (14377/62500)⟩⟩, ⟨.polynomial 1, [96, 25, 94, 82, 51], ⟨24, true, (108311/500000)⟩⟩, ⟨.polynomial 4, [10, 78, 91, 79, 63], ⟨138, true, (219653/1000000)⟩⟩, ⟨.polynomial 32, [11, 67, 89, 78, 60], ⟨139, true, (6271/50000)⟩⟩, ⟨.polynomial 33, [28, 69, 26, 74, 55], ⟨148, true, (41073/250000)⟩⟩, ⟨.polynomial 7, [83, 14, 76, 12, 82, 93, 54], ⟨47, true, (123049/1000000)⟩⟩, ⟨.polynomial 42, [68, 87, 69, 86, 27, 24, 58], ⟨167, true, (46569/500000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (46569/500000)⟩, ⟨47, true, (123049/1000000)⟩, ⟨148, true, (41073/250000)⟩, ⟨139, true, (6271/50000)⟩, ⟨138, true, (219653/1000000)⟩, ⟨24, true, (108311/500000)⟩, ⟨18, true, (14377/62500)⟩, ⟨569, true, (327683/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [84, 101, 13, 91, 15, 87, 68], ⟨126, true, (139763/1000000)⟩⟩, ⟨.polynomial 35, [85, 87, 10, 91, 82, 32, 58], ⟨346, true, (27463/200000)⟩⟩, ⟨.polynomial 12, [89, 6, 88, 86, 33, 83, 63], ⟨468, true, (154151/1000000)⟩⟩, ⟨.polynomial 36, [106, 78, 98, 91, 20, 81, 68], ⟨257, true, (21043/200000)⟩⟩, ⟨.polynomial 14, [102, 79, 99, 88, 18, 82, 69], ⟨357, true, (187781/1000000)⟩⟩, ⟨.polynomial 37, [1, 7, 15, 83, 16, 80, 65], ⟨578, true, (101869/1000000)⟩⟩, ⟨.polynomial 38, [108, 3, 12, 93, 106, 15, 63], ⟨46, true, (40551/250000)⟩⟩, ⟨.polynomial 39, [91, 99, 20, 86, 22, 4, 75], ⟨168, true, (165897/1000000)⟩⟩]
def state18 : List Endpoint := [⟨168, true, (165897/1000000)⟩, ⟨46, true, (40551/250000)⟩, ⟨578, true, (101869/1000000)⟩, ⟨357, true, (187781/1000000)⟩, ⟨257, true, (21043/200000)⟩, ⟨468, true, (154151/1000000)⟩, ⟨346, true, (27463/200000)⟩, ⟨126, true, (139763/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨168, true, (165897/1000000)⟩, ⟨46, true, (40551/250000)⟩, ⟨578, true, (101869/1000000)⟩, ⟨357, true, (187781/1000000)⟩, ⟨468, true, (154151/1000000)⟩, ⟨346, true, (27463/200000)⟩, ⟨126, true, (139763/1000000)⟩, ⟨167, true, (46569/500000)⟩, ⟨47, true, (123049/1000000)⟩, ⟨139, true, (6271/50000)⟩, ⟨24, true, (108311/500000)⟩, ⟨569, true, (327683/1000000)⟩, ⟨469, true, (354567/1000000)⟩, ⟨258, true, (4449/12500)⟩, ⟨15, true, (325463/1000000)⟩, ⟨37, true, (4089/12500)⟩, ⟨13, true, (176063/500000)⟩, ⟨17, true, (139463/1000000)⟩, ⟨27, true, (108873/1000000)⟩, ⟨579, true, (61299/500000)⟩, ⟨568, true, (83/500)⟩, ⟨456, true, (3303/25000)⟩, ⟨16, true, (83063/500000)⟩, ⟨256, true, (2423/25000)⟩, ⟨469, false, (723427/1000000)⟩, ⟨146, false, (365813/500000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨156, false, (144103/200000)⟩, ⟨569, false, (163741/250000)⟩, ⟨356, true, (76667/500000)⟩, ⟨358, true, (104461/1000000)⟩, ⟨135, false, (87473/100000)⟩, ⟨128, false, (830220185879/1000000000000)⟩, ⟨258, false, (411157586147/500000000000)⟩, ⟨249, false, (876393/1000000)⟩, ⟨124, false, (43800476689/50000000000)⟩, ⟨123, false, (65812646137/100000000000)⟩, ⟨234, false, (65702982179/100000000000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨15, false, (3290646787/5000000000)⟩, ⟨14, false, (37619/50000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨35, false, (87473/100000)⟩, ⟨34, false, (41196487899/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (36107066703/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1557317721/12500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (53543553093/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106259/200000)⟩, ⟨345, true, (12527/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨245, true, (8844174743/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (31355947869/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137415228147/250000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17405969881/100000000000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 15, 16, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [14, 44, 22, 19, 26, 45, 27], ⟨79, true, (99641/1000000)⟩⟩, ⟨.polynomial 17, [9, 18, 51], ⟨14, true, (44439/125000)⟩⟩, ⟨.polynomial 18, [64, 63, 6], ⟨248, true, (340151/1000000)⟩⟩, ⟨.polynomial 20, [9, 64, 3], ⟨128, true, (19933/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 33, 30, 76, 72, 13, 50], ⟨169, true, (12679/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [46, 59, 72, 77, 75, 8, 7], ⟨567, true, (112283/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [46, 56, 23, 14, 82, 68, 12], ⟨267, true, (100647/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [46, 55, 24, 77, 17, 71, 70], ⟨247, true, (11629/50000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (11629/50000)⟩, ⟨267, true, (100647/1000000)⟩, ⟨567, true, (112283/1000000)⟩, ⟨169, true, (12679/125000)⟩, ⟨128, true, (19933/50000)⟩, ⟨248, true, (340151/1000000)⟩, ⟨14, true, (44439/125000)⟩, ⟨79, true, (99641/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [47, 56, 25, 78, 75, 28, 8], ⟨678, true, (11877/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [47, 28, 8, 79, 10, 30, 21], ⟨467, true, (84579/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 15, 72, 76, 87, 26, 8], ⟨16, true, (33367/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 16, 73, 77, 29, 26, 19], ⟨67, true, (141771/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 68, 18, 78, 76, 72, 65], ⟨456, true, (132121/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [49, 69, 19, 79, 26, 43, 60], ⟨568, true, (166051/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [39, 21, 4, 64, 65, 60, 25], ⟨579, true, (122831/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [39, 59, 64, 5, 25, 91, 89], ⟨27, true, (27223/250000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (27223/250000)⟩, ⟨579, true, (122831/1000000)⟩, ⟨568, true, (166051/1000000)⟩, ⟨456, true, (132121/1000000)⟩, ⟨67, true, (141771/1000000)⟩, ⟨16, true, (33367/200000)⟩, ⟨467, true, (84579/500000)⟩, ⟨678, true, (11877/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [44, 60, 1, 10, 30, 5, 84], ⟨17, true, (69927/500000)⟩⟩, ⟨.polynomial 21, [89, 6, 73], ⟨13, true, (70567/200000)⟩⟩, ⟨.polynomial 22, [90, 6, 73], ⟨37, true, (327771/1000000)⟩⟩, ⟨.polynomial 23, [27, 2, 69], ⟨14, true, (355903/1000000)⟩⟩, ⟨.polynomial 24, [90, 3, 68], ⟨15, true, (162927/500000)⟩⟩, ⟨.polynomial 25, [44, 82, 7], ⟨258, true, (355971/1000000)⟩⟩, ⟨.polynomial 27, [15, 83, 13], ⟨278, true, (312417/1000000)⟩⟩, ⟨.polynomial 28, [73, 13, 30], ⟨146, true, (11103/31250)⟩⟩]
def state21 : List Endpoint := [⟨146, true, (11103/31250)⟩, ⟨278, true, (312417/1000000)⟩, ⟨258, true, (355971/1000000)⟩, ⟨15, true, (162927/500000)⟩, ⟨14, true, (355903/1000000)⟩, ⟨37, true, (327771/1000000)⟩, ⟨13, true, (70567/200000)⟩, ⟨17, true, (69927/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 29, [14, 73, 68], ⟨469, true, (177579/500000)⟩⟩, ⟨.polynomial 30, [19, 10, 69], ⟨569, true, (164057/500000)⟩⟩, ⟨.polynomial 31, [8, 95, 97, 5, 68], ⟨18, true, (230411/1000000)⟩⟩, ⟨.polynomial 1, [104, 24, 102, 90, 59], ⟨24, true, (216647/1000000)⟩⟩, ⟨.polynomial 4, [10, 86, 99, 87, 71], ⟨138, true, (219733/1000000)⟩⟩, ⟨.polynomial 32, [11, 75, 97, 86, 68], ⟨139, true, (125521/1000000)⟩⟩, ⟨.polynomial 33, [27, 77, 26, 82, 63], ⟨148, true, (41143/250000)⟩⟩, ⟨.polynomial 7, [91, 14, 84, 12, 90, 101, 62], ⟨47, true, (61599/500000)⟩⟩]
def state22 : List Endpoint := [⟨47, true, (61599/500000)⟩, ⟨148, true, (41143/250000)⟩, ⟨139, true, (125521/1000000)⟩, ⟨138, true, (219733/1000000)⟩, ⟨24, true, (216647/1000000)⟩, ⟨18, true, (230411/1000000)⟩, ⟨569, true, (164057/500000)⟩, ⟨469, true, (177579/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 42, [76, 95, 77, 94, 27, 24, 66], ⟨167, true, (46583/500000)⟩⟩, ⟨.polynomial 43, [92, 109, 13, 99, 15, 95, 76], ⟨126, true, (139967/1000000)⟩⟩, ⟨.polynomial 35, [93, 95, 10, 99, 90, 31, 66], ⟨346, true, (137417/1000000)⟩⟩, ⟨.polynomial 12, [97, 6, 96, 94, 32, 91, 71], ⟨468, true, (77097/500000)⟩⟩, ⟨.polynomial 36, [114, 86, 106, 99, 20, 89, 76], ⟨257, true, (52609/500000)⟩⟩, ⟨.polynomial 14, [110, 87, 107, 96, 18, 90, 77], ⟨357, true, (187889/1000000)⟩⟩, ⟨.polynomial 37, [1, 7, 15, 91, 16, 88, 73], ⟨578, true, (101989/1000000)⟩⟩, ⟨.polynomial 38, [116, 3, 12, 101, 114, 15, 71], ⟨46, true, (81241/500000)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (81241/500000)⟩, ⟨578, true, (101989/1000000)⟩, ⟨357, true, (187889/1000000)⟩, ⟨257, true, (52609/500000)⟩, ⟨468, true, (77097/500000)⟩, ⟨346, true, (137417/1000000)⟩, ⟨126, true, (139967/1000000)⟩, ⟨167, true, (46583/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨46, true, (81241/500000)⟩, ⟨578, true, (101989/1000000)⟩, ⟨357, true, (187889/1000000)⟩, ⟨468, true, (77097/500000)⟩, ⟨346, true, (137417/1000000)⟩, ⟨126, true, (139967/1000000)⟩, ⟨167, true, (46583/500000)⟩, ⟨47, true, (61599/500000)⟩, ⟨139, true, (125521/1000000)⟩, ⟨24, true, (216647/1000000)⟩, ⟨569, true, (164057/500000)⟩, ⟨469, true, (177579/500000)⟩, ⟨258, true, (355971/1000000)⟩, ⟨15, true, (162927/500000)⟩, ⟨14, true, (355903/1000000)⟩, ⟨37, true, (327771/1000000)⟩, ⟨13, true, (70567/200000)⟩, ⟨17, true, (69927/500000)⟩, ⟨27, true, (27223/250000)⟩, ⟨579, true, (122831/1000000)⟩, ⟨568, true, (166051/1000000)⟩, ⟨456, true, (132121/1000000)⟩, ⟨16, true, (33367/200000)⟩, ⟨256, true, (2423/25000)⟩, ⟨469, false, (723427/1000000)⟩, ⟨146, false, (365813/500000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨156, false, (144103/200000)⟩, ⟨569, false, (163741/250000)⟩, ⟨356, true, (76667/500000)⟩, ⟨358, true, (104461/1000000)⟩, ⟨135, false, (87473/100000)⟩, ⟨128, false, (830220185879/1000000000000)⟩, ⟨258, false, (411157586147/500000000000)⟩, ⟨249, false, (876393/1000000)⟩, ⟨124, false, (43800476689/50000000000)⟩, ⟨123, false, (65812646137/100000000000)⟩, ⟨234, false, (65702982179/100000000000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨15, false, (3290646787/5000000000)⟩, ⟨14, false, (37619/50000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨35, false, (87473/100000)⟩, ⟨34, false, (41196487899/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (36107066703/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1557317721/12500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (53543553093/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106259/200000)⟩, ⟨345, true, (12527/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨245, true, (8844174743/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (31355947869/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137415228147/250000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (17405969881/100000000000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 39, [59, 67, 14, 54, 16, 3, 43], ⟨168, true, (41543/250000)⟩⟩, ⟨.polynomial 40, [14, 45, 23, 20, 27, 46, 28], ⟨79, true, (49933/500000)⟩⟩, ⟨.polynomial 17, [9, 19, 52], ⟨14, true, (89013/250000)⟩⟩, ⟨.polynomial 18, [65, 64, 6], ⟨248, true, (170097/500000)⟩⟩, ⟨.polynomial 20, [9, 65, 3], ⟨128, true, (399139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 34, 31, 77, 73, 13, 51], ⟨169, true, (50729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [47, 60, 73, 78, 76, 8, 7], ⟨567, true, (4493/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [47, 57, 24, 14, 83, 69, 12], ⟨267, true, (10069/100000)⟩⟩]
def state24 : List Endpoint := [⟨267, true, (10069/100000)⟩, ⟨567, true, (4493/40000)⟩, ⟨169, true, (50729/500000)⟩, ⟨128, true, (399139/1000000)⟩, ⟨248, true, (170097/500000)⟩, ⟨14, true, (89013/250000)⟩, ⟨79, true, (49933/500000)⟩, ⟨168, true, (41543/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [47, 56, 25, 78, 17, 72, 71], ⟨247, true, (29073/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [48, 57, 26, 79, 76, 29, 8], ⟨678, true, (118863/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [48, 29, 8, 80, 10, 31, 21], ⟨467, true, (21163/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 15, 73, 77, 88, 27, 8], ⟨16, true, (41753/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 16, 74, 78, 30, 27, 19], ⟨67, true, (70949/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [49, 69, 18, 79, 25, 43, 60], ⟨568, true, (83029/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [39, 20, 3, 64, 65, 60, 24], ⟨579, true, (61443/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [39, 59, 64, 4, 24, 91, 89], ⟨27, true, (21779/200000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (21779/200000)⟩, ⟨579, true, (61443/500000)⟩, ⟨568, true, (83029/500000)⟩, ⟨67, true, (70949/500000)⟩, ⟨16, true, (41753/250000)⟩, ⟨467, true, (21163/125000)⟩, ⟨678, true, (118863/1000000)⟩, ⟨247, true, (29073/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [44, 60, 1, 9, 29, 4, 84], ⟨17, true, (139949/1000000)⟩⟩, ⟨.polynomial 21, [89, 5, 73], ⟨13, true, (88253/250000)⟩⟩, ⟨.polynomial 22, [90, 5, 73], ⟨37, true, (163949/500000)⟩⟩, ⟨.polynomial 23, [26, 2, 69], ⟨14, true, (356147/1000000)⟩⟩, ⟨.polynomial 24, [90, 3, 68], ⟨15, true, (325949/1000000)⟩⟩, ⟨.polynomial 25, [44, 82, 7], ⟨258, true, (177989/500000)⟩⟩, ⟨.polynomial 27, [14, 83, 12], ⟨278, true, (312553/1000000)⟩⟩, ⟨.polynomial 28, [73, 12, 29], ⟨146, true, (35547/100000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (35547/100000)⟩, ⟨278, true, (312553/1000000)⟩, ⟨258, true, (177989/500000)⟩, ⟨15, true, (325949/1000000)⟩, ⟨14, true, (356147/1000000)⟩, ⟨37, true, (163949/500000)⟩, ⟨13, true, (88253/250000)⟩, ⟨17, true, (139949/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [13, 73, 68], ⟨469, true, (44413/125000)⟩⟩, ⟨.polynomial 30, [18, 10, 69], ⟨569, true, (328211/1000000)⟩⟩, ⟨.polynomial 31, [8, 95, 97, 5, 68], ⟨18, true, (46101/200000)⟩⟩, ⟨.polynomial 1, [104, 23, 102, 90, 59], ⟨24, true, (54163/250000)⟩⟩, ⟨.polynomial 4, [10, 86, 99, 87, 71], ⟨138, true, (219753/1000000)⟩⟩, ⟨.polynomial 32, [11, 75, 97, 86, 68], ⟨139, true, (62773/500000)⟩⟩, ⟨.polynomial 33, [26, 77, 25, 82, 63], ⟨148, true, (164641/1000000)⟩⟩, ⟨.polynomial 7, [91, 14, 84, 12, 90, 101, 62], ⟨47, true, (12323/100000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (12323/100000)⟩, ⟨148, true, (164641/1000000)⟩, ⟨139, true, (62773/500000)⟩, ⟨138, true, (219753/1000000)⟩, ⟨24, true, (54163/250000)⟩, ⟨18, true, (46101/200000)⟩, ⟨569, true, (328211/1000000)⟩, ⟨469, true, (44413/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 42, [76, 95, 77, 94, 26, 23, 66], ⟨167, true, (93173/1000000)⟩⟩, ⟨.polynomial 43, [92, 109, 13, 99, 15, 95, 76], ⟨126, true, (70007/500000)⟩⟩, ⟨.polynomial 35, [93, 95, 10, 99, 90, 30, 66], ⟨346, true, (68721/500000)⟩⟩, ⟨.polynomial 12, [97, 6, 96, 94, 31, 91, 71], ⟨468, true, (154203/1000000)⟩⟩, ⟨.polynomial 36, [114, 86, 106, 99, 20, 89, 76], ⟨257, true, (105219/1000000)⟩⟩, ⟨.polynomial 14, [110, 87, 107, 96, 18, 90, 77], ⟨357, true, (18791/100000)⟩⟩, ⟨.polynomial 37, [1, 7, 15, 91, 16, 88, 73], ⟨578, true, (51009/500000)⟩⟩, ⟨.polynomial 38, [116, 3, 12, 101, 114, 15, 71], ⟨46, true, (20319/125000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (20319/125000)⟩, ⟨578, true, (51009/500000)⟩, ⟨357, true, (18791/100000)⟩, ⟨257, true, (105219/1000000)⟩, ⟨468, true, (154203/1000000)⟩, ⟨346, true, (68721/500000)⟩, ⟨126, true, (70007/500000)⟩, ⟨167, true, (93173/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨46, true, (20319/125000)⟩, ⟨578, true, (51009/500000)⟩, ⟨357, true, (18791/100000)⟩, ⟨257, true, (105219/1000000)⟩, ⟨468, true, (154203/1000000)⟩, ⟨346, true, (68721/500000)⟩, ⟨126, true, (70007/500000)⟩, ⟨167, true, (93173/1000000)⟩, ⟨47, true, (12323/100000)⟩, ⟨139, true, (62773/500000)⟩, ⟨24, true, (54163/250000)⟩, ⟨569, true, (328211/1000000)⟩, ⟨469, true, (44413/125000)⟩, ⟨258, true, (177989/500000)⟩, ⟨15, true, (325949/1000000)⟩, ⟨14, true, (356147/1000000)⟩, ⟨37, true, (163949/500000)⟩, ⟨13, true, (88253/250000)⟩, ⟨17, true, (139949/1000000)⟩, ⟨27, true, (21779/200000)⟩, ⟨579, true, (61443/500000)⟩, ⟨568, true, (83029/500000)⟩, ⟨16, true, (41753/250000)⟩, ⟨247, true, (29073/125000)⟩, ⟨456, true, (132121/1000000)⟩, ⟨256, true, (2423/25000)⟩, ⟨469, false, (723427/1000000)⟩, ⟨146, false, (365813/500000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨156, false, (144103/200000)⟩, ⟨569, false, (163741/250000)⟩, ⟨356, true, (76667/500000)⟩, ⟨358, true, (104461/1000000)⟩, ⟨135, false, (87473/100000)⟩, ⟨128, false, (830220185879/1000000000000)⟩, ⟨258, false, (411157586147/500000000000)⟩, ⟨249, false, (876393/1000000)⟩, ⟨124, false, (43800476689/50000000000)⟩, ⟨123, false, (65812646137/100000000000)⟩, ⟨234, false, (65702982179/100000000000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨15, false, (3290646787/5000000000)⟩, ⟨14, false, (37619/50000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨35, false, (87473/100000)⟩, ⟨34, false, (41196487899/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (36107066703/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1557317721/12500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (53543553093/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106259/200000)⟩, ⟨345, true, (12527/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨245, true, (8844174743/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (31355947869/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137415228147/250000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 39, [61, 69, 15, 56, 17, 4, 45], ⟨168, true, (166237/1000000)⟩⟩, ⟨.polynomial 40, [15, 47, 23, 21, 29, 48, 30], ⟨79, true, (99921/1000000)⟩⟩, ⟨.polynomial 17, [10, 20, 54], ⟨14, true, (356179/1000000)⟩⟩, ⟨.polynomial 18, [67, 66, 7], ⟨248, true, (340203/1000000)⟩⟩, ⟨.polynomial 20, [10, 67, 3], ⟨128, true, (399251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 36, 33, 79, 75, 14, 53], ⟨169, true, (12683/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [49, 62, 75, 80, 78, 8, 7], ⟨567, true, (56167/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [49, 59, 25, 15, 85, 71, 13], ⟨267, true, (1007/10000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (1007/10000)⟩, ⟨567, true, (56167/500000)⟩, ⟨169, true, (12683/125000)⟩, ⟨128, true, (399251/1000000)⟩, ⟨248, true, (340203/1000000)⟩, ⟨14, true, (356179/1000000)⟩, ⟨79, true, (99921/1000000)⟩, ⟨168, true, (166237/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [49, 58, 26, 80, 77, 29, 7], ⟨678, true, (29721/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [49, 29, 7, 81, 9, 33, 21], ⟨467, true, (169341/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [49, 15, 74, 78, 89, 27, 7], ⟨16, true, (33411/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 16, 75, 79, 30, 27, 19], ⟨67, true, (141923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [50, 70, 18, 80, 25, 44, 61], ⟨568, true, (166059/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 20, 3, 65, 66, 61, 24], ⟨579, true, (61449/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [40, 60, 65, 4, 24, 92, 90], ⟨27, true, (3403/31250)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [45, 61, 1, 8, 29, 4, 85], ⟨17, true, (34993/250000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (34993/250000)⟩, ⟨27, true, (3403/31250)⟩, ⟨579, true, (61449/500000)⟩, ⟨568, true, (166059/1000000)⟩, ⟨67, true, (141923/1000000)⟩, ⟨16, true, (33411/200000)⟩, ⟨467, true, (169341/1000000)⟩, ⟨678, true, (29721/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 21, [90, 5, 74], ⟨13, true, (70611/200000)⟩⟩, ⟨.polynomial 22, [91, 5, 74], ⟨37, true, (327923/1000000)⟩⟩, ⟨.polynomial 23, [26, 2, 70], ⟨14, true, (178101/500000)⟩⟩, ⟨.polynomial 24, [91, 3, 69], ⟨15, true, (81493/250000)⟩⟩, ⟨.polynomial 25, [45, 83, 7], ⟨258, true, (355979/1000000)⟩⟩, ⟨.polynomial 27, [13, 84, 12], ⟨278, true, (39073/125000)⟩⟩, ⟨.polynomial 28, [74, 12, 29], ⟨146, true, (177757/500000)⟩⟩, ⟨.polynomial 29, [13, 74, 69], ⟨469, true, (355341/1000000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (355341/1000000)⟩, ⟨146, true, (177757/500000)⟩, ⟨278, true, (39073/125000)⟩, ⟨258, true, (355979/1000000)⟩, ⟨15, true, (81493/250000)⟩, ⟨14, true, (178101/500000)⟩, ⟨37, true, (327923/1000000)⟩, ⟨13, true, (70611/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [17, 10, 70], ⟨569, true, (41029/125000)⟩⟩, ⟨.polynomial 31, [8, 96, 98, 5, 69], ⟨18, true, (3602/15625)⟩⟩, ⟨.polynomial 1, [105, 22, 103, 91, 60], ⟨24, true, (216653/1000000)⟩⟩, ⟨.polynomial 4, [10, 87, 100, 88, 72], ⟨138, true, (109879/500000)⟩⟩, ⟨.polynomial 32, [11, 76, 98, 87, 69], ⟨139, true, (7847/62500)⟩⟩, ⟨.polynomial 33, [25, 78, 24, 83, 64], ⟨148, true, (164657/1000000)⟩⟩, ⟨.polynomial 7, [92, 14, 85, 12, 91, 102, 63], ⟨47, true, (123237/1000000)⟩⟩, ⟨.polynomial 42, [77, 96, 78, 95, 25, 54, 67], ⟨167, true, (3727/40000)⟩⟩]
def state32 : List Endpoint := [⟨167, true, (3727/40000)⟩, ⟨47, true, (123237/1000000)⟩, ⟨148, true, (164657/1000000)⟩, ⟨139, true, (7847/62500)⟩, ⟨138, true, (109879/500000)⟩, ⟨24, true, (216653/1000000)⟩, ⟨18, true, (3602/15625)⟩, ⟨569, true, (41029/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨167, true, (3727/40000)⟩, ⟨47, true, (123237/1000000)⟩, ⟨148, true, (164657/1000000)⟩, ⟨139, true, (7847/62500)⟩, ⟨138, true, (109879/500000)⟩, ⟨24, true, (216653/1000000)⟩, ⟨18, true, (3602/15625)⟩, ⟨569, true, (41029/125000)⟩, ⟨469, true, (355341/1000000)⟩, ⟨146, true, (177757/500000)⟩, ⟨278, true, (39073/125000)⟩, ⟨258, true, (355979/1000000)⟩, ⟨15, true, (81493/250000)⟩, ⟨14, true, (178101/500000)⟩, ⟨37, true, (327923/1000000)⟩, ⟨13, true, (70611/200000)⟩, ⟨17, true, (34993/250000)⟩, ⟨27, true, (3403/31250)⟩, ⟨579, true, (61449/500000)⟩, ⟨568, true, (166059/1000000)⟩, ⟨16, true, (33411/200000)⟩, ⟨248, true, (340203/1000000)⟩, ⟨257, true, (105219/1000000)⟩, ⟨456, true, (132121/1000000)⟩, ⟨256, true, (2423/25000)⟩, ⟨146, false, (365813/500000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨156, false, (144103/200000)⟩, ⟨569, false, (163741/250000)⟩, ⟨356, true, (76667/500000)⟩, ⟨358, true, (104461/1000000)⟩, ⟨128, false, (830220185879/1000000000000)⟩, ⟨258, false, (411157586147/500000000000)⟩, ⟨249, false, (876393/1000000)⟩, ⟨124, false, (43800476689/50000000000)⟩, ⟨123, false, (65812646137/100000000000)⟩, ⟨234, false, (65702982179/100000000000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨15, false, (3290646787/5000000000)⟩, ⟨14, false, (37619/50000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨35, false, (87473/100000)⟩, ⟨34, false, (41196487899/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (36107066703/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1557317721/12500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106259/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨245, true, (8844174743/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (31355947869/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137415228147/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 28, 35, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 43, [57, 72, 13, 63, 15, 59, 42], ⟨126, true, (5601/40000)⟩⟩, ⟨.polynomial 35, [58, 59, 10, 63, 56, 22, 32], ⟨346, true, (17181/125000)⟩⟩, ⟨.polynomial 12, [61, 6, 60, 59, 23, 57, 37], ⟨468, true, (30841/200000)⟩⟩, ⟨.polynomial 14, [73, 52, 70, 60, 17, 55, 42], ⟨357, true, (93957/500000)⟩⟩, ⟨.polynomial 37, [26, 6, 14, 56, 15, 53, 38], ⟨578, true, (12753/125000)⟩⟩, ⟨.polynomial 38, [78, 2, 11, 64, 76, 14, 36], ⟨46, true, (162569/1000000)⟩⟩, ⟨.polynomial 39, [63, 70, 19, 59, 21, 3, 48], ⟨168, true, (41563/250000)⟩⟩, ⟨.polynomial 40, [19, 50, 27, 25, 33, 51, 34], ⟨79, true, (49967/500000)⟩⟩]
def state33 : List Endpoint := [⟨79, true, (49967/500000)⟩, ⟨168, true, (41563/250000)⟩, ⟨46, true, (162569/1000000)⟩, ⟨578, true, (12753/125000)⟩, ⟨357, true, (93957/500000)⟩, ⟨468, true, (30841/200000)⟩, ⟨346, true, (17181/125000)⟩, ⟨126, true, (5601/40000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 17, [9, 24, 57], ⟨14, true, (356209/1000000)⟩⟩, ⟨.polynomial 18, [68, 67, 6], ⟨248, true, (68041/200000)⟩⟩, ⟨.polynomial 20, [9, 68, 3], ⟨128, true, (399277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 40, 37, 80, 76, 14, 56], ⟨169, true, (50733/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [52, 65, 76, 81, 79, 8, 7], ⟨567, true, (7021/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [52, 62, 29, 14, 85, 72, 12], ⟨267, true, (50351/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [52, 61, 30, 81, 19, 75, 74], ⟨247, true, (46517/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [53, 62, 31, 82, 79, 34, 8], ⟨678, true, (118889/1000000)⟩⟩]
def state34 : List Endpoint := [⟨678, true, (118889/1000000)⟩, ⟨247, true, (46517/200000)⟩, ⟨267, true, (50351/500000)⟩, ⟨567, true, (7021/62500)⟩, ⟨169, true, (50733/500000)⟩, ⟨128, true, (399277/1000000)⟩, ⟨248, true, (68041/200000)⟩, ⟨14, true, (356209/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [53, 34, 8, 83, 10, 39, 24], ⟨467, true, (3387/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [53, 15, 76, 80, 90, 32, 8], ⟨16, true, (33413/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [54, 16, 77, 81, 35, 32, 19], ⟨67, true, (17741/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [54, 74, 18, 82, 30, 49, 65], ⟨568, true, (8303/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [45, 20, 3, 69, 70, 65, 27], ⟨579, true, (122901/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [49, 64, 0, 8, 33, 3, 86], ⟨17, true, (69989/500000)⟩⟩, ⟨.polynomial 21, [91, 4, 77], ⟨13, true, (70613/200000)⟩⟩, ⟨.polynomial 22, [92, 4, 77], ⟨37, true, (40991/125000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (40991/125000)⟩, ⟨13, true, (70613/200000)⟩, ⟨17, true, (69989/500000)⟩, ⟨579, true, (122901/1000000)⟩, ⟨568, true, (8303/50000)⟩, ⟨67, true, (17741/125000)⟩, ⟨16, true, (33413/200000)⟩, ⟨467, true, (3387/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (40991/125000)⟩, ⟨13, true, (70613/200000)⟩, ⟨17, true, (69989/500000)⟩, ⟨579, true, (122901/1000000)⟩, ⟨568, true, (8303/50000)⟩, ⟨16, true, (33413/200000)⟩, ⟨467, true, (3387/20000)⟩, ⟨678, true, (118889/1000000)⟩, ⟨247, true, (46517/200000)⟩, ⟨267, true, (50351/500000)⟩, ⟨169, true, (50733/500000)⟩, ⟨128, true, (399277/1000000)⟩, ⟨248, true, (68041/200000)⟩, ⟨167, true, (3727/40000)⟩, ⟨47, true, (123237/1000000)⟩, ⟨257, true, (105219/1000000)⟩, ⟨456, true, (132121/1000000)⟩, ⟨256, true, (2423/25000)⟩, ⟨146, false, (365813/500000)⟩, ⟨56, true, (227509/1000000)⟩, ⟨156, false, (144103/200000)⟩, ⟨128, false, (830220185879/1000000000000)⟩, ⟨258, false, (411157586147/500000000000)⟩, ⟨249, false, (876393/1000000)⟩, ⟨124, false, (43800476689/50000000000)⟩, ⟨123, false, (65812646137/100000000000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨14, false, (37619/50000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨35, false, (87473/100000)⟩, ⟨34, false, (41196487899/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (36107066703/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1557317721/12500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106259/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (31355947869/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137415228147/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 24, 25, 46, 47, 48, 49, 50, 51, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 23, [14, 2, 37], ⟨14, true, (71243/200000)⟩⟩, ⟨.polynomial 24, [52, 3, 36], ⟨15, true, (162989/500000)⟩⟩, ⟨.polynomial 25, [19, 47, 6], ⟨258, true, (17799/50000)⟩⟩, ⟨.polynomial 27, [12, 48, 10], ⟨278, true, (312591/1000000)⟩⟩, ⟨.polynomial 28, [41, 10, 17], ⟨146, true, (14221/40000)⟩⟩, ⟨.polynomial 29, [11, 41, 36], ⟨469, true, (7107/20000)⟩⟩, ⟨.polynomial 31, [7, 56, 58, 4, 35], ⟨18, true, (230533/1000000)⟩⟩, ⟨.polynomial 4, [8, 50, 59, 51, 37], ⟨138, true, (219759/1000000)⟩⟩]
def state36 : List Endpoint := [⟨138, true, (219759/1000000)⟩, ⟨18, true, (230533/1000000)⟩, ⟨469, true, (7107/20000)⟩, ⟨146, true, (14221/40000)⟩, ⟨278, true, (312591/1000000)⟩, ⟨258, true, (17799/50000)⟩, ⟨15, true, (162989/500000)⟩, ⟨14, true, (71243/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 33, [20, 42, 19, 47, 30], ⟨148, true, (8233/50000)⟩⟩, ⟨.polynomial 42, [40, 56, 41, 55, 19, 17, 32], ⟨167, true, (11647/125000)⟩⟩, ⟨.polynomial 43, [54, 66, 9, 58, 11, 56, 40], ⟨126, true, (35007/250000)⟩⟩, ⟨.polynomial 12, [57, 3, 56, 55, 23, 53, 36], ⟨468, true, (77103/500000)⟩⟩, ⟨.polynomial 14, [66, 49, 63, 56, 12, 52, 39], ⟨357, true, (37583/200000)⟩⟩, ⟨.polynomial 37, [28, 4, 9, 53, 10, 50, 37], ⟨578, true, (51013/500000)⟩⟩, ⟨.polynomial 38, [71, 2, 7, 60, 69, 9, 35], ⟨46, true, (162573/1000000)⟩⟩, ⟨.polynomial 40, [13, 46, 20, 18, 34, 47, 35], ⟨79, true, (99937/1000000)⟩⟩]
def state37 : List Endpoint := [⟨79, true, (99937/1000000)⟩, ⟨46, true, (162573/1000000)⟩, ⟨578, true, (51013/500000)⟩, ⟨357, true, (37583/200000)⟩, ⟨468, true, (77103/500000)⟩, ⟨126, true, (35007/250000)⟩, ⟨167, true, (11647/125000)⟩, ⟨148, true, (8233/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨79, true, (99937/1000000)⟩, ⟨46, true, (162573/1000000)⟩, ⟨578, true, (51013/500000)⟩, ⟨357, true, (37583/200000)⟩, ⟨468, true, (77103/500000)⟩, ⟨126, true, (35007/250000)⟩, ⟨167, true, (11647/125000)⟩, ⟨469, true, (7107/20000)⟩, ⟨579, true, (122901/1000000)⟩, ⟨456, true, (132121/1000000)⟩, ⟨146, false, (365813/500000)⟩, ⟨59, false, (65812646137/100000000000)⟩, ⟨38, false, (49989215259/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106259/200000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 10, 19, 32, 34, 42, 44, 47, 48, 49, 52, 53, 54, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 44, [24, 13, 5, 16, 23, 14, 10], ⟨279, true, (24289/250000)⟩⟩, ⟨.polynomial 18, [24, 23, 5], ⟨248, true, (170103/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [14, 21, 28, 31, 29, 5, 4], ⟨567, true, (112337/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [14, 11, 3, 30, 4, 12, 10], ⟨467, true, (21169/125000)⟩⟩, ⟨.polynomial 30, [1, 12, 17], ⟨569, true, (164119/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [15, 11, 1, 22, 23, 20, 0], ⟨579, true, (61451/500000)⟩⟩, ⟨.polynomial 30, [3, 0, 19], ⟨569, true, (328239/1000000)⟩⟩]
def state38 : List Endpoint := [⟨569, true, (328239/1000000)⟩, ⟨579, true, (61451/500000)⟩, ⟨569, true, (164119/500000)⟩, ⟨467, true, (21169/125000)⟩, ⟨567, true, (112337/1000000)⟩, ⟨248, true, (170103/500000)⟩, ⟨279, true, (24289/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-170103/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-328239/1000000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-24289/250000),[])]
def factor8 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation19
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (170103/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((170103/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (328239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((328239/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (24289/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((24289/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation19.terms (by simpa [CoordinateRelation19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((123849/1000000),(117267/250000)), ((6181/50000),(231131/500000)), ((56627/100000),(437259/500000)), ((265717/500000),(437259/500000)), ((531417/1000000),(437259/500000)), ((265717/500000),(876151/1000000)), ((354061/1000000),(644757/1000000)), ((123849/1000000),(193607/500000)), ((220763/1000000),(551597/1000000)), ((451353/1000000),(782803/1000000)), ((738747/1000000),1), ((133393/1000000),(486347/1000000)), ((6181/50000),(249949/500000)), ((175997/250000),1)]

def box0 : Box := [((12381/100000),(117301/250000)), ((123607/1000000),(57839/125000)), ((566061/1000000),(437293/500000)), ((106259/200000),(87473/100000)), ((132777/250000),(87473/100000)), ((106259/200000),(87619/100000)), ((88463/250000),(322417/500000)), ((61919/500000),(199459/500000)), ((216583/1000000),(8629/15625)), ((446889/1000000),(783003/1000000)), ((184613/250000),1), ((13319/100000),(243271/500000)), ((123607/1000000),(250049/500000)), ((140769/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(13319/100000)⟩, ⟨1,11,false,(243271/500000)⟩, ⟨2,2,false,(437293/500000)⟩, ⟨2,10,true,(184613/250000)⟩, ⟨3,13,true,(140769/200000)⟩, ⟨4,7,true,(61919/500000)⟩, ⟨5,12,false,(250049/500000)⟩, ⟨6,6,false,(322417/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12381/100000),(117301/250000)), ((123607/1000000),(462407/1000000)), ((566061/1000000),(437293/500000)), ((106259/200000),(87473/100000)), ((132777/250000),(437293/500000)), ((106259/200000),(87619/100000)), ((176999/500000),(322417/500000)), ((61919/500000),(77477/200000)), ((220763/1000000),(551819/1000000)), ((451259/1000000),(195717/250000)), ((184613/250000),1), ((13319/100000),(243271/500000)), ((123607/1000000),(250049/500000)), ((140769/200000),1)]
def cutGroup1 : List Cut := [⟨7,8,true,(220763/1000000)⟩, ⟨8,9,false,(195717/250000)⟩, ⟨9,8,false,(551819/1000000)⟩, ⟨9,9,true,(451259/1000000)⟩, ⟨10,7,false,(77477/200000)⟩, ⟨11,1,false,(462407/1000000)⟩, ⟨11,6,true,(176999/500000)⟩, ⟨12,4,false,(437293/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61919/500000),(58639/125000)), ((123607/1000000),(462407/1000000)), ((566207/1000000),(437293/500000)), ((531387/1000000),(437293/500000)), ((106259/200000),(437293/500000)), ((531387/1000000),(438081/500000)), ((176999/500000),(322417/500000)), ((61919/500000),(77477/200000)), ((220763/1000000),(551819/1000000)), ((451259/1000000),(195717/250000)), ((184613/250000),1), ((13319/100000),(243271/500000)), ((123607/1000000),(250049/500000)), ((140769/200000),1)]
def cutGroup2 : List Cut := [⟨13,0,true,(61919/500000)⟩, ⟨14,5,false,(438081/500000)⟩, ⟨15,2,true,(566207/1000000)⟩, ⟨16,3,false,(437293/500000)⟩, ⟨16,4,true,(106259/200000)⟩, ⟨17,0,false,(58639/125000)⟩, ⟨18,3,true,(531387/1000000)⟩, ⟨19,5,true,(531387/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61919/500000),(58639/125000)), ((123607/1000000),(462407/1000000)), ((566207/1000000),(174907/200000)), ((531387/1000000),(437293/500000)), ((106259/200000),(437293/500000)), ((531387/1000000),(438081/500000)), ((176999/500000),(644783/1000000)), ((61919/500000),(77477/200000)), ((220763/1000000),(551819/1000000)), ((451259/1000000),(156563/200000)), ((369341/500000),1), ((133347/1000000),(243199/500000)), ((123607/1000000),(249977/500000)), ((703953/1000000),1)]
def cutGroup3 : List Cut := [⟨0,11,true,(133347/1000000)⟩, ⟨1,11,false,(243199/500000)⟩, ⟨2,2,false,(174907/200000)⟩, ⟨2,10,true,(369341/500000)⟩, ⟨3,13,true,(703953/1000000)⟩, ⟨5,12,false,(249977/500000)⟩, ⟨6,6,false,(644783/1000000)⟩, ⟨8,9,false,(156563/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61919/500000),(58639/125000)), ((123607/1000000),(462313/1000000)), ((113249/200000),(174907/200000)), ((531387/1000000),(174907/200000)), ((106259/200000),(174907/200000)), ((531387/1000000),(438081/500000)), ((88509/250000),(644783/1000000)), ((61919/500000),(193629/500000)), ((220763/1000000),(551647/1000000)), ((225667/500000),(156563/200000)), ((369341/500000),1), ((133347/1000000),(243199/500000)), ((123607/1000000),(249977/500000)), ((703953/1000000),1)]
def cutGroup4 : List Cut := [⟨9,8,false,(551647/1000000)⟩, ⟨9,9,true,(225667/500000)⟩, ⟨10,7,false,(193629/500000)⟩, ⟨11,1,false,(462313/1000000)⟩, ⟨11,6,true,(88509/250000)⟩, ⟨12,4,false,(174907/200000)⟩, ⟨15,2,true,(113249/200000)⟩, ⟨16,3,false,(174907/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61919/500000),(234541/500000)), ((123607/1000000),(462313/1000000)), ((113249/200000),(437259/500000)), ((531417/1000000),(174907/200000)), ((531387/1000000),(174907/200000)), ((531417/1000000),(438081/500000)), ((88509/250000),(644783/1000000)), ((61919/500000),(193629/500000)), ((220763/1000000),(551647/1000000)), ((225667/500000),(156563/200000)), ((738747/1000000),1), ((133393/1000000),(486347/1000000)), ((123607/1000000),(249977/500000)), ((703953/1000000),1)]
def cutGroup5 : List Cut := [⟨16,4,true,(531387/1000000)⟩, ⟨17,0,false,(234541/500000)⟩, ⟨18,3,true,(531417/1000000)⟩, ⟨19,5,true,(531417/1000000)⟩, ⟨0,11,true,(133393/1000000)⟩, ⟨1,11,false,(486347/1000000)⟩, ⟨2,2,false,(437259/500000)⟩, ⟨2,10,true,(738747/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((61919/500000),(234541/500000)), ((123607/1000000),(462313/1000000)), ((113249/200000),(437259/500000)), ((531417/1000000),(174907/200000)), ((531387/1000000),(174907/200000)), ((531417/1000000),(438081/500000)), ((88509/250000),(644757/1000000)), ((123849/1000000),(193607/500000)), ((220763/1000000),(551597/1000000)), ((451353/1000000),(782803/1000000)), ((738747/1000000),1), ((133393/1000000),(486347/1000000)), ((123607/1000000),(249949/500000)), ((175997/250000),1)]
def cutGroup6 : List Cut := [⟨3,13,true,(175997/250000)⟩, ⟨4,7,true,(123849/1000000)⟩, ⟨5,12,false,(249949/500000)⟩, ⟨6,6,false,(644757/1000000)⟩, ⟨8,9,false,(782803/1000000)⟩, ⟨9,8,false,(551597/1000000)⟩, ⟨9,9,true,(451353/1000000)⟩, ⟨10,7,false,(193607/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123849/1000000),(234541/500000)), ((6181/50000),(231131/500000)), ((56627/100000),(437259/500000)), ((531417/1000000),(174907/200000)), ((531387/1000000),(437259/500000)), ((531417/1000000),(876151/1000000)), ((354061/1000000),(644757/1000000)), ((123849/1000000),(193607/500000)), ((220763/1000000),(551597/1000000)), ((451353/1000000),(782803/1000000)), ((738747/1000000),1), ((133393/1000000),(486347/1000000)), ((6181/50000),(249949/500000)), ((175997/250000),1)]
def cutGroup7 : List Cut := [⟨11,1,false,(231131/500000)⟩, ⟨11,6,true,(354061/1000000)⟩, ⟨12,4,false,(437259/500000)⟩, ⟨13,0,true,(123849/1000000)⟩, ⟨14,5,false,(876151/1000000)⟩, ⟨20,12,true,(6181/50000)⟩, ⟨21,1,true,(6181/50000)⟩, ⟨15,2,true,(56627/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨16,3,false,(437259/500000)⟩, ⟨16,4,true,(531417/1000000)⟩, ⟨17,0,false,(117267/250000)⟩, ⟨18,3,true,(265717/500000)⟩, ⟨19,5,true,(265717/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmpmm
