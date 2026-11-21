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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmmpm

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

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,8,7) true, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((237364047467/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((228059846917/3921875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9881801766673/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((145410001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13193363926231/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((166182851481629/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb13 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb6
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht6 (by rfl)
  have hf13 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb14 := (Bracket.fact (0,8,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    exact p.entry_cap_outside (k := 1) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (2,4,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,7,8) false) :=
    Plucker.infer_sound (p := ⟨2,0,4,7,8⟩) ht15
      (by decide : Plucker.infer ⟨2,0,4,7,8⟩ tb15 = some (Bracket.fact (2,7,8) false))
  let tb16 := (Bracket.fact (2,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨56, false, (1034998048233911/1575025000000000)⟩, ⟨46, false, (3926415718661/6275000000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (1034998048233911/1575025000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((1034998048233911/1575025000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) false (3926415718661/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 6 false
              [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((3926415718661/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52504236289/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52504236289/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (5241569629/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5241569629/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2611937041581/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2611937041581/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (1058530371/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-1058530371/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [[(1,[27, 347]), (-1,[37, 247]), (-1,[47, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (-1,[367, 45]), (1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 4 0 5 6 7
def clause : Clause := [[(1,[56, 347]), (-1,[567, 34]), (-1,[67, 345]), (-1,[57, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 5 6 0 3 4 7
def clause : Clause := [[(-1,[34, 567]), (1,[347, 56]), (-1,[47, 356]), (-1,[37, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (-1,[45, 367]), (1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (-1,[36, 347]), (1,[37, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 43, 40], ⟨347, false, (229991/500000)⟩⟩, ⟨.polynomial 1, [47, 41, 44, 42, 10], ⟨57, true, (837/6250)⟩⟩, ⟨.polynomial 2, [48, 39, 47, 40, 8], ⟨15, true, (108579/1000000)⟩⟩, ⟨.polynomial 3, [50, 24, 47, 27, 10], ⟨346, true, (159429/1000000)⟩⟩, ⟨.polynomial 4, [50, 25, 48, 26, 11], ⟨356, true, (159429/1000000)⟩⟩, ⟨.polynomial 5, [48, 33, 45, 37, 4], ⟨27, true, (112817/1000000)⟩⟩, ⟨.polynomial 6, [1, 46, 19, 53, 26, 47, 10], ⟨357, true, (30363/200000)⟩⟩, ⟨.polynomial 7, [52, 36, 28, 57, 51, 37, 9], ⟨16, true, (72773/500000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (72773/500000)⟩, ⟨357, true, (30363/200000)⟩, ⟨27, true, (112817/1000000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨346, true, (159429/1000000)⟩, ⟨15, true, (108579/1000000)⟩, ⟨57, true, (837/6250)⟩, ⟨347, false, (229991/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [21, 55, 44, 33, 6, 4, 11], ⟨347, true, (148187/1000000)⟩⟩, ⟨.polynomial 9, [31, 49, 6, 0, 54, 27, 17], ⟨147, true, (23593/250000)⟩⟩, ⟨.polynomial 10, [57, 23, 50, 5, 53, 29, 13], ⟨347, true, (80133/500000)⟩⟩, ⟨.polynomial 11, [58, 24, 36, 47, 52, 31, 19], ⟨467, true, (13071/125000)⟩⟩, ⟨.polynomial 12, [6, 52, 40], ⟨24, true, (298817/1000000)⟩⟩, ⟨.polynomial 13, [22, 53, 2], ⟨37, false, (144679/250000)⟩⟩, ⟨.polynomial 14, [22, 58, 9], ⟨56, false, (312033/500000)⟩⟩, ⟨.polynomial 15, [59, 7, 36], ⟨13, true, (165773/500000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (165773/500000)⟩, ⟨56, false, (312033/500000)⟩, ⟨37, false, (144679/250000)⟩, ⟨24, true, (298817/1000000)⟩, ⟨467, true, (13071/125000)⟩, ⟨347, true, (80133/500000)⟩, ⟨147, true, (23593/250000)⟩, ⟨347, true, (148187/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [14, 52, 29], ⟨56, true, (3999/12500)⟩⟩, ⟨.polynomial 17, [29, 2], ⟨59, true, (68/625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [26, 13, 1, 62, 27, 59], ⟨46, false, (114909/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [27, 12, 17, 62, 58, 42, 36], ⟨478, true, (3913/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [27, 41, 12, 64, 28, 17], ⟨56, false, (614179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, true⟩, [28, 42, 13, 65, 26, 21], ⟨146, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 42, 58, 66, 61, 45, 2], ⟨468, true, (128067/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [4, 11, 59, 63, 5, 39, 35], ⟨579, true, (62991/500000)⟩⟩]
def state2 : List Endpoint := [⟨579, true, (62991/500000)⟩, ⟨468, true, (128067/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨56, false, (614179/1000000)⟩, ⟨478, true, (3913/31250)⟩, ⟨46, false, (114909/200000)⟩, ⟨59, true, (68/625)⟩, ⟨56, true, (3999/12500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [3, 37, 60, 22, 71, 49, 20], ⟨347, true, (54431/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 38, 61, 23, 64, 42, 2], ⟨478, true, (12881/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [4, 37, 14, 16, 13, 75, 74], ⟨27, true, (119021/1000000)⟩⟩, ⟨.polynomial 18, [0, 67, 55], ⟨24, true, (305021/1000000)⟩⟩, ⟨.polynomial 0, [37, 68, 3], ⟨37, false, (260629/500000)⟩⟩, ⟨.polynomial 19, [69, 63, 3], ⟨48, true, (31481/100000)⟩⟩, ⟨.polynomial 20, [43, 6, 40], ⟨569, true, (155991/500000)⟩⟩, ⟨.polynomial 2, [77, 68, 15, 13, 37], ⟨15, true, (120729/1000000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (120729/1000000)⟩, ⟨569, true, (155991/500000)⟩, ⟨48, true, (31481/100000)⟩, ⟨37, false, (260629/500000)⟩, ⟨24, true, (305021/1000000)⟩, ⟨27, true, (119021/1000000)⟩, ⟨478, true, (12881/100000)⟩, ⟨347, true, (54431/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨15, true, (120729/1000000)⟩, ⟨569, true, (155991/500000)⟩, ⟨48, true, (31481/100000)⟩, ⟨37, false, (260629/500000)⟩, ⟨24, true, (305021/1000000)⟩, ⟨347, true, (54431/250000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨56, false, (614179/1000000)⟩, ⟨46, false, (114909/200000)⟩, ⟨13, true, (165773/500000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 7, 10, 11, 13, 16, 27, 33, 34, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 72, 73, 74, 75, 76, 78, 79, 80, 81, 83] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [48, 26, 46, 5, 3], ⟨346, true, (20333/125000)⟩⟩, ⟨.polynomial 6, [11, 43, 21, 49, 27, 44, 9], ⟨357, true, (82669/500000)⟩⟩, ⟨.polynomial 7, [11, 36, 29, 6, 48, 37, 14], ⟨16, true, (156617/1000000)⟩⟩, ⟨.polynomial 22, [49, 36, 29, 7, 48, 37, 15], ⟨67, true, (95399/1000000)⟩⟩, ⟨.polynomial 9, [32, 46, 4, 9, 13, 29, 20], ⟨147, true, (5579/50000)⟩⟩, ⟨.polynomial 11, [53, 25, 35, 1, 48, 31, 21], ⟨467, true, (52453/500000)⟩⟩, ⟨.polynomial 15, [52, 3, 33], ⟨13, true, (342617/1000000)⟩⟩, ⟨.polynomial 23, [53, 3, 33], ⟨37, true, (281399/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (281399/1000000)⟩, ⟨13, true, (342617/1000000)⟩, ⟨467, true, (52453/500000)⟩, ⟨147, true, (5579/50000)⟩, ⟨67, true, (95399/1000000)⟩, ⟨16, true, (156617/1000000)⟩, ⟨357, true, (82669/500000)⟩, ⟨346, true, (20333/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 17, [9, 15], ⟨59, true, (124677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [26, 14, 51, 1, 56, 52], ⟨57, true, (33601/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [26, 8, 0, 2, 12, 39, 34], ⟨478, true, (134841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [26, 38, 8, 57, 27, 11], ⟨56, false, (612467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 38, 8, 58, 14, 41, 1], ⟨468, true, (140039/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [21, 7, 9, 55, 4, 36, 14], ⟨579, true, (134229/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [2, 34, 10, 4, 62, 44, 13], ⟨347, true, (8749/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 35, 11, 5, 17, 39, 2], ⟨478, true, (137003/1000000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (137003/1000000)⟩, ⟨347, true, (8749/40000)⟩, ⟨579, true, (134229/1000000)⟩, ⟨468, true, (140039/1000000)⟩, ⟨56, false, (612467/1000000)⟩, ⟨478, true, (134841/1000000)⟩, ⟨57, true, (33601/250000)⟩, ⟨59, true, (124677/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [22, 35, 10, 11, 20, 66, 65], ⟨27, true, (23961/200000)⟩⟩, ⟨.polynomial 18, [0, 59, 50], ⟨24, true, (61161/200000)⟩⟩, ⟨.polynomial 0, [35, 60, 3], ⟨37, false, (520257/1000000)⟩⟩, ⟨.polynomial 19, [61, 58, 3], ⟨48, true, (323003/1000000)⟩⟩, ⟨.polynomial 20, [40, 6, 38], ⟨569, true, (320229/1000000)⟩⟩, ⟨.polynomial 2, [68, 62, 14, 12, 35], ⟨15, true, (128701/1000000)⟩⟩, ⟨.polynomial 21, [70, 48, 68, 7, 3], ⟨346, true, (40789/250000)⟩⟩, ⟨.polynomial 7, [16, 57, 50, 5, 69, 58, 35], ⟨16, true, (9893/62500)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (9893/62500)⟩, ⟨346, true, (40789/250000)⟩, ⟨15, true, (128701/1000000)⟩, ⟨569, true, (320229/1000000)⟩, ⟨48, true, (323003/1000000)⟩, ⟨37, false, (520257/1000000)⟩, ⟨24, true, (61161/200000)⟩, ⟨27, true, (23961/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 22, [70, 57, 50, 6, 16, 58, 36], ⟨67, true, (11981/125000)⟩⟩, ⟨.polynomial 9, [53, 67, 3, 10, 18, 50, 41], ⟨147, true, (114881/1000000)⟩⟩, ⟨.polynomial 11, [74, 46, 56, 1, 69, 52, 42], ⟨467, true, (104969/1000000)⟩⟩, ⟨.polynomial 15, [73, 3, 54], ⟨13, true, (10759/31250)⟩⟩, ⟨.polynomial 23, [74, 3, 54], ⟨37, true, (35231/125000)⟩⟩, ⟨.polynomial 17, [8, 17], ⟨59, true, (32127/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [47, 15, 72, 1, 77, 73], ⟨57, true, (26899/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [46, 58, 7, 77, 47, 9], ⟨56, false, (611343/1000000)⟩⟩]
def state7 : List Endpoint := [⟨56, false, (611343/1000000)⟩, ⟨57, true, (26899/200000)⟩, ⟨59, true, (32127/250000)⟩, ⟨37, true, (35231/125000)⟩, ⟨13, true, (10759/31250)⟩, ⟨467, true, (104969/1000000)⟩, ⟨147, true, (114881/1000000)⟩, ⟨67, true, (11981/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [13, 58, 7, 78, 12, 61, 16], ⟨468, true, (7099/50000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [41, 6, 8, 75, 3, 56, 12], ⟨579, true, (34067/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [2, 54, 9, 3, 82, 64, 11], ⟨347, true, (109507/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 55, 10, 4, 15, 59, 2], ⟨478, true, (34691/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [42, 55, 9, 10, 18, 86, 85], ⟨27, true, (23981/200000)⟩⟩, ⟨.polynomial 18, [0, 79, 70], ⟨24, true, (61181/200000)⟩⟩, ⟨.polynomial 0, [55, 80, 3], ⟨37, false, (16249/31250)⟩⟩, ⟨.polynomial 19, [81, 78, 3], ⟨48, true, (81191/250000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (81191/250000)⟩, ⟨37, false, (16249/31250)⟩, ⟨24, true, (61181/200000)⟩, ⟨27, true, (23981/200000)⟩, ⟨478, true, (34691/250000)⟩, ⟨347, true, (109507/500000)⟩, ⟨579, true, (34067/250000)⟩, ⟨468, true, (7099/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨48, true, (81191/250000)⟩, ⟨37, false, (16249/31250)⟩, ⟨24, true, (61181/200000)⟩, ⟨478, true, (34691/250000)⟩, ⟨347, true, (109507/500000)⟩, ⟨579, true, (34067/250000)⟩, ⟨56, false, (611343/1000000)⟩, ⟨59, true, (32127/250000)⟩, ⟨37, true, (35231/125000)⟩, ⟨13, true, (10759/31250)⟩, ⟨15, true, (128701/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 8, 10, 11, 12, 18, 46, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [22, 5, 20], ⟨569, true, (80567/250000)⟩⟩, ⟨.polynomial 24, [50, 11, 10, 46, 19], ⟨14, true, (167901/1000000)⟩⟩, ⟨.polynomial 2, [50, 45, 11, 9, 18], ⟨15, true, (65267/500000)⟩⟩, ⟨.polynomial 21, [52, 31, 50, 7, 4], ⟨346, true, (163299/1000000)⟩⟩, ⟨.polynomial 7, [13, 40, 33, 6, 51, 41, 18], ⟨16, true, (79269/500000)⟩⟩, ⟨.polynomial 22, [52, 40, 33, 7, 13, 41, 19], ⟨67, true, (3837/40000)⟩⟩, ⟨.polynomial 9, [36, 50, 3, 10, 15, 33, 24], ⟨147, true, (115559/1000000)⟩⟩, ⟨.polynomial 11, [56, 29, 39, 1, 52, 35, 25], ⟨467, true, (5249/50000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (5249/50000)⟩, ⟨147, true, (115559/1000000)⟩, ⟨67, true, (3837/40000)⟩, ⟨16, true, (79269/500000)⟩, ⟨346, true, (163299/1000000)⟩, ⟨15, true, (65267/500000)⟩, ⟨14, true, (167901/1000000)⟩, ⟨569, true, (80567/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [55, 3, 37], ⟨13, true, (172269/500000)⟩⟩, ⟨.polynomial 23, [56, 3, 37], ⟨37, true, (11277/40000)⟩⟩, ⟨.polynomial 17, [9, 16], ⟨59, true, (129681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [30, 15, 55, 1, 59, 56], ⟨57, true, (13451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,4, false⟩, [29, 41, 7, 59, 31, 10], ⟨46, false, (143463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [30, 42, 8, 60, 31, 10], ⟨56, false, (122217/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 42, 8, 61, 14, 45, 17], ⟨468, true, (142637/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [2, 7, 9, 59, 4, 40, 14], ⟨579, true, (68433/500000)⟩⟩]
def state10 : List Endpoint := [⟨579, true, (68433/500000)⟩, ⟨468, true, (142637/1000000)⟩, ⟨56, false, (122217/200000)⟩, ⟨46, false, (143463/250000)⟩, ⟨57, true, (13451/100000)⟩, ⟨59, true, (129681/1000000)⟩, ⟨37, true, (11277/40000)⟩, ⟨13, true, (172269/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [2, 38, 10, 4, 65, 48, 12], ⟨347, true, (219087/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 39, 11, 5, 17, 43, 2], ⟨478, true, (139197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [29, 39, 10, 11, 20, 69, 68], ⟨27, true, (119917/1000000)⟩⟩, ⟨.polynomial 18, [0, 63, 54], ⟨24, true, (305917/1000000)⟩⟩, ⟨.polynomial 0, [39, 64, 3], ⟨37, false, (103979/200000)⟩⟩, ⟨.polynomial 19, [65, 62, 3], ⟨48, true, (325197/1000000)⟩⟩, ⟨.polynomial 20, [44, 6, 42], ⟨569, true, (161433/500000)⟩⟩, ⟨.polynomial 24, [72, 20, 14, 68, 41], ⟨14, true, (169401/1000000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (169401/1000000)⟩, ⟨569, true, (161433/500000)⟩, ⟨48, true, (325197/1000000)⟩, ⟨37, false, (103979/200000)⟩, ⟨24, true, (305917/1000000)⟩, ⟨27, true, (119917/1000000)⟩, ⟨478, true, (139197/1000000)⟩, ⟨347, true, (219087/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [72, 67, 15, 13, 40], ⟨15, true, (131057/1000000)⟩⟩, ⟨.polynomial 21, [74, 53, 72, 8, 4], ⟨346, true, (32667/200000)⟩⟩, ⟨.polynomial 7, [17, 62, 55, 6, 73, 63, 40], ⟨16, true, (79287/500000)⟩⟩, ⟨.polynomial 22, [74, 62, 55, 7, 17, 63, 41], ⟨67, true, (47969/500000)⟩⟩, ⟨.polynomial 9, [58, 72, 3, 11, 19, 55, 46], ⟨147, true, (115727/1000000)⟩⟩, ⟨.polynomial 11, [78, 51, 61, 1, 74, 57, 47], ⟨467, true, (52491/500000)⟩⟩, ⟨.polynomial 15, [77, 3, 59], ⟨13, true, (172287/500000)⟩⟩, ⟨.polynomial 23, [78, 3, 59], ⟨37, true, (140969/500000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (140969/500000)⟩, ⟨13, true, (172287/500000)⟩, ⟨467, true, (52491/500000)⟩, ⟨147, true, (115727/1000000)⟩, ⟨67, true, (47969/500000)⟩, ⟨16, true, (79287/500000)⟩, ⟨346, true, (32667/200000)⟩, ⟨15, true, (131057/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [9, 18], ⟨59, true, (130003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [52, 16, 77, 1, 81, 78], ⟨57, true, (134513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,4, false⟩, [51, 63, 7, 81, 53, 10], ⟨46, false, (573641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [52, 64, 8, 82, 53, 10], ⟨56, false, (611011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 64, 8, 83, 14, 67, 18], ⟨468, true, (142799/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [2, 7, 9, 81, 4, 62, 14], ⟨579, true, (68519/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [2, 60, 10, 4, 87, 70, 12], ⟨347, true, (219107/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 61, 11, 5, 17, 65, 2], ⟨478, true, (27861/200000)⟩⟩]
def state13 : List Endpoint := [⟨478, true, (27861/200000)⟩, ⟨347, true, (219107/1000000)⟩, ⟨579, true, (68519/500000)⟩, ⟨468, true, (142799/1000000)⟩, ⟨56, false, (611011/1000000)⟩, ⟨46, false, (573641/1000000)⟩, ⟨57, true, (134513/1000000)⟩, ⟨59, true, (130003/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨478, true, (27861/200000)⟩, ⟨347, true, (219107/1000000)⟩, ⟨579, true, (68519/500000)⟩, ⟨56, false, (611011/1000000)⟩, ⟨57, true, (134513/1000000)⟩, ⟨59, true, (130003/1000000)⟩, ⟨37, true, (140969/500000)⟩, ⟨13, true, (172287/500000)⟩, ⟨467, true, (52491/500000)⟩, ⟨147, true, (115727/1000000)⟩, ⟨15, true, (131057/1000000)⟩, ⟨24, true, (305917/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 15, 20, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [12, 22, 8, 9, 11, 52, 51], ⟨27, true, (119919/1000000)⟩⟩, ⟨.polynomial 18, [0, 46, 37], ⟨24, true, (305919/1000000)⟩⟩, ⟨.polynomial 0, [22, 47, 3], ⟨37, false, (4159/8000)⟩⟩, ⟨.polynomial 19, [48, 45, 3], ⟨48, true, (65061/200000)⟩⟩, ⟨.polynomial 20, [27, 6, 25], ⟨569, true, (161519/500000)⟩⟩, ⟨.polynomial 24, [55, 15, 12, 51, 24], ⟨14, true, (84911/500000)⟩⟩, ⟨.polynomial 2, [55, 50, 13, 11, 23], ⟨15, true, (32799/250000)⟩⟩, ⟨.polynomial 21, [57, 36, 55, 8, 4], ⟨346, true, (10209/62500)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (10209/62500)⟩, ⟨15, true, (32799/250000)⟩, ⟨14, true, (84911/500000)⟩, ⟨569, true, (161519/500000)⟩, ⟨48, true, (65061/200000)⟩, ⟨37, false, (4159/8000)⟩, ⟨24, true, (305919/1000000)⟩, ⟨27, true, (119919/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [15, 45, 38, 6, 56, 46, 23], ⟨16, true, (7929/50000)⟩⟩, ⟨.polynomial 22, [57, 45, 38, 7, 15, 46, 24], ⟨67, true, (4797/50000)⟩⟩, ⟨.polynomial 15, [58, 1, 40], ⟨13, true, (17229/50000)⟩⟩, ⟨.polynomial 23, [59, 1, 40], ⟨37, true, (14097/50000)⟩⟩, ⟨.polynomial 25, [57, 2, 20], ⟨46, true, (146961/500000)⟩⟩, ⟨.polynomial 17, [8, 16], ⟨59, true, (26019/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [34, 15, 59, 2, 34], ⟨347, false, (228521/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [35, 16, 60, 3, 34, 48], ⟨357, false, (439641/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, false, (439641/1000000)⟩, ⟨347, false, (228521/500000)⟩, ⟨59, true, (26019/200000)⟩, ⟨46, true, (146961/500000)⟩, ⟨37, true, (14097/50000)⟩, ⟨13, true, (17229/50000)⟩, ⟨67, true, (4797/50000)⟩, ⟨16, true, (7929/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,4, false⟩, [34, 46, 7, 64, 36, 10], ⟨46, false, (573581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [35, 47, 8, 65, 36, 10], ⟨56, false, (38187/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 47, 8, 66, 14, 50, 18], ⟨468, true, (3571/25000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [2, 27, 9, 64, 5, 45, 14], ⟨579, true, (137087/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [2, 43, 10, 24, 70, 53, 12], ⟨347, true, (27389/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 44, 11, 25, 17, 48, 2], ⟨478, true, (34833/250000)⟩⟩, ⟨.polynomial 0, [42, 67, 1], ⟨37, false, (51987/100000)⟩⟩, ⟨.polynomial 19, [68, 65, 1], ⟨48, true, (81333/250000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (81333/250000)⟩, ⟨37, false, (51987/100000)⟩, ⟨478, true, (34833/250000)⟩, ⟨347, true, (27389/125000)⟩, ⟨579, true, (137087/1000000)⟩, ⟨468, true, (3571/25000)⟩, ⟨56, false, (38187/62500)⟩, ⟨46, false, (573581/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [47, 4, 45], ⟨569, true, (323087/1000000)⟩⟩, ⟨.polynomial 24, [75, 18, 14, 71, 44], ⟨14, true, (169933/1000000)⟩⟩, ⟨.polynomial 2, [75, 70, 15, 12, 43], ⟨15, true, (26247/200000)⟩⟩, ⟨.polynomial 21, [77, 56, 75, 6, 4], ⟨346, true, (163347/1000000)⟩⟩, ⟨.polynomial 7, [17, 65, 58, 26, 76, 66, 43], ⟨16, true, (158581/1000000)⟩⟩, ⟨.polynomial 15, [77, 0, 59], ⟨13, true, (344581/1000000)⟩⟩, ⟨.polynomial 17, [5, 12], ⟨59, true, (130121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,4, false⟩, [49, 61, 2, 79, 51, 5], ⟨46, false, (286783/500000)⟩⟩]
def state17 : List Endpoint := [⟨46, false, (286783/500000)⟩, ⟨59, true, (130121/1000000)⟩, ⟨13, true, (344581/1000000)⟩, ⟨16, true, (158581/1000000)⟩, ⟨346, true, (163347/1000000)⟩, ⟨15, true, (26247/200000)⟩, ⟨14, true, (169933/1000000)⟩, ⟨569, true, (323087/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨46, false, (286783/500000)⟩, ⟨59, true, (130121/1000000)⟩, ⟨13, true, (344581/1000000)⟩, ⟨16, true, (158581/1000000)⟩, ⟨346, true, (163347/1000000)⟩, ⟨15, true, (26247/200000)⟩, ⟨569, true, (323087/1000000)⟩, ⟨48, true, (81333/250000)⟩, ⟨37, false, (51987/100000)⟩, ⟨478, true, (34833/250000)⟩, ⟨357, false, (439641/1000000)⟩, ⟨347, false, (228521/500000)⟩, ⟨46, true, (146961/500000)⟩, ⟨67, true, (4797/50000)⟩, ⟨57, true, (134513/1000000)⟩, ⟨467, true, (52491/500000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 16, 17, 19, 22, 36, 40, 45, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [20, 31, 3, 47, 21, 5], ⟨56, false, (305493/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [9, 31, 14, 48, 8, 34, 10], ⟨468, true, (2857/20000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [2, 17, 15, 46, 3, 29, 8], ⟨579, true, (137101/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [2, 27, 16, 17, 52, 37, 7], ⟨347, true, (219113/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 28, 17, 18, 11, 32, 2], ⟨478, true, (69669/500000)⟩⟩, ⟨.polynomial 0, [27, 49, 1], ⟨37, false, (519869/1000000)⟩⟩, ⟨.polynomial 19, [50, 47, 1], ⟨48, true, (162669/500000)⟩⟩, ⟨.polynomial 20, [31, 4, 30], ⟨569, true, (323101/1000000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (323101/1000000)⟩, ⟨48, true, (162669/500000)⟩, ⟨37, false, (519869/1000000)⟩, ⟨478, true, (69669/500000)⟩, ⟨347, true, (219113/1000000)⟩, ⟨579, true, (137101/1000000)⟩, ⟨468, true, (2857/20000)⟩, ⟨56, false, (305493/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [57, 13, 10, 53, 29], ⟨14, true, (42491/250000)⟩⟩, ⟨.polynomial 2, [57, 52, 11, 10, 28], ⟨15, true, (65623/500000)⟩⟩, ⟨.polynomial 17, [2, 9], ⟨59, true, (130129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,4, false⟩, [31, 42, 14, 58, 33, 2], ⟨46, false, (573561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [32, 43, 15, 59, 33, 2], ⟨56, false, (122197/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 43, 26, 60, 6, 46, 8], ⟨468, true, (35713/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [2, 29, 27, 58, 3, 41, 6], ⟨579, true, (27421/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [2, 39, 28, 29, 64, 49, 19], ⟨347, true, (109557/500000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (109557/500000)⟩, ⟨579, true, (27421/200000)⟩, ⟨468, true, (35713/250000)⟩, ⟨56, false, (122197/200000)⟩, ⟨46, false, (573561/1000000)⟩, ⟨59, true, (130129/1000000)⟩, ⟨15, true, (65623/500000)⟩, ⟨14, true, (42491/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 40, 29, 30, 9, 44, 2], ⟨478, true, (6967/50000)⟩⟩, ⟨.polynomial 0, [39, 61, 1], ⟨37, false, (129967/250000)⟩⟩, ⟨.polynomial 19, [62, 59, 1], ⟨48, true, (16267/50000)⟩⟩, ⟨.polynomial 20, [43, 4, 42], ⟨569, true, (64621/200000)⟩⟩, ⟨.polynomial 24, [69, 10, 22, 65, 41], ⟨14, true, (169973/1000000)⟩⟩, ⟨.polynomial 2, [69, 64, 23, 10, 40], ⟨15, true, (131249/1000000)⟩⟩, ⟨.polynomial 21, [71, 52, 69, 6, 4], ⟨346, true, (40837/250000)⟩⟩, ⟨.polynomial 6, [39, 67, 47, 72, 53, 68, 11], ⟨357, true, (82811/500000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (82811/500000)⟩, ⟨346, true, (40837/250000)⟩, ⟨15, true, (131249/1000000)⟩, ⟨14, true, (169973/1000000)⟩, ⟨569, true, (64621/200000)⟩, ⟨48, true, (16267/50000)⟩, ⟨37, false, (129967/250000)⟩, ⟨478, true, (6967/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 9, [56, 68, 2, 8, 26, 53, 45], ⟨147, true, (14473/125000)⟩⟩, ⟨.polynomial 26, [65, 62, 2], ⟨234, true, (87337/250000)⟩⟩, ⟨.polynomial 17, [6, 13], ⟨59, true, (130131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,4, false⟩, [47, 58, 30, 74, 49, 6], ⟨46, false, (14339/25000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [0, 43, 41, 72, 1, 55, 8], ⟨579, true, (68553/500000)⟩⟩, ⟨.polynomial 20, [53, 0, 52], ⟨569, true, (161553/500000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (161553/500000)⟩, ⟨579, true, (68553/500000)⟩, ⟨46, false, (14339/25000)⟩, ⟨59, true, (130131/1000000)⟩, ⟨234, true, (87337/250000)⟩, ⟨147, true, (14473/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-344581/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-16267/50000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-87337/250000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-161553/500000),[])]
def factor5 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-82811/500000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-14473/125000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-146961/500000),[])]
def factor10 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation18
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (103978809/100000000)
end CoordinateRelation18
def factor18 : Polynomial := [((220/251),[2, 11]), ((4098681059/25100000000),[0, 2]), ((-4098681059/25100000000),[0, 10]), ((-103978809/100000000),[4, 11]), ((103978809/100000000),[10]), ((-103978809/100000000),[2])]
namespace CoordinateRelation19
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (103978809/100000000)
end CoordinateRelation19
def factor19 : Polynomial := [((189/251),[5, 12]), ((7198681059/25100000000),[0, 12]), ((-103978809/100000000),[5]), ((103978809/100000000),[13]), ((-103978809/100000000),[3, 12])]
namespace CoordinateRelation20
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (1038361/1000000)
end CoordinateRelation20
def factor20 : Polynomial := [((-40628611/251000000),[1, 13]), ((220/251),[5, 12]), ((40628611/251000000),[1, 5]), ((-1038361/1000000),[5]), ((1038361/1000000),[13]), ((-1038361/1000000),[3, 12])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor22 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor28 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((228521/500000),[])]
def factor29 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((439641/1000000),[])]
def factor30 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor39 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (344581/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((344581/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (16267/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((16267/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (87337/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((87337/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (161553/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((161553/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (82811/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((82811/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (14473/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((14473/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (146961/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((146961/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have hr := signed_clause hs CoordinateRelation17.terms (by simpa [CoordinateRelation17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (4099/10000) (103978809/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (4099/10000) (1058530371/6300100000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (1058530371/6300100000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 0 4 5 9 1 true (4099/10000) (3049/10000) (3049/10000) (103978809/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (4099/10000) (1058530371/6300100000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (1058530371/6300100000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.terms) hs (by decide +kernel) hr
    have hU := hb (⟨14, false, (189/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((189/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (0,1,9)) :=
      Bracket.read_sound (b := (0,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (0,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor19
    norm_num [CoordinateRelation19.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 2 4 5 9 1 true (1023/2500) (3049/10000) (3049/10000) (1038361/1000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (1023/2500) (5275891581/31500500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨245, true, (5275891581/31500500000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.terms) hs (by decide +kernel) hr
    have hU := hb (⟨124, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (2,1,9)) :=
      Bracket.read_sound (b := (2,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (2,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor20
    norm_num [CoordinateRelation20.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, false, (228521/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((228521/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (439641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((439641/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((126501/1000000),(94953/200000)), ((62249/500000),(16321/40000)), ((181881/250000),(859459/1000000)), ((181881/250000),(859459/1000000)), ((181881/250000),(859459/1000000)), ((181881/250000),(873499/1000000)), ((18917/50000),(614689/1000000)), ((5763/40000),(376913/1000000)), ((16189/50000),(655449/1000000)), ((195543/500000),(159009/250000)), ((223963/250000),1), ((20097/100000),(526131/1000000)), ((62249/500000),(486679/1000000)), ((217823/250000),1)]

def box0 : Box := [((31/251),(483359/1000000)), ((31/251),(2987/6250)), ((529671/1000000),(220/251)), ((719069/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((51321/200000),(161721/250000)), ((31/251),(514461/1000000)), ((214859/1000000),(710873/1000000)), ((370523/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(110231/200000)), ((31/251),(25393/50000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(719069/1000000)⟩, ⟨1,0,false,(483359/1000000)⟩, ⟨2,11,false,(110231/200000)⟩, ⟨3,1,false,(2987/6250)⟩, ⟨4,12,false,(25393/50000)⟩, ⟨5,8,false,(710873/1000000)⟩, ⟨6,8,true,(214859/1000000)⟩, ⟨7,6,true,(51321/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(483359/1000000)), ((31/251),(232729/500000)), ((529671/1000000),(220/251)), ((719069/1000000),(220/251)), ((23343/55000),(220/251)), ((719069/1000000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(208637/500000)), ((214859/1000000),(710873/1000000)), ((370523/1000000),(669829/1000000)), ((702049/1000000),1), ((31/251),(110231/200000)), ((31/251),(25393/50000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨8,9,false,(760711/1000000)⟩, ⟨9,7,false,(71/160)⟩, ⟨10,9,false,(669829/1000000)⟩, ⟨11,7,false,(54277/125000)⟩, ⟨12,1,false,(232729/500000)⟩, ⟨12,6,true,(88279/250000)⟩, ⟨12,7,false,(208637/500000)⟩, ⟨13,5,true,(719069/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(483359/1000000)), ((31/251),(232729/500000)), ((719069/1000000),(220/251)), ((719069/1000000),(220/251)), ((719069/1000000),(220/251)), ((719069/1000000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(208637/500000)), ((214859/1000000),(710873/1000000)), ((370523/1000000),(669829/1000000)), ((733291/1000000),1), ((199159/1000000),(110231/200000)), ((31/251),(25393/50000)), ((11456/15625),1)]
def cutGroup2 : List Cut := [⟨14,4,true,(113637/250000)⟩, ⟨15,2,true,(22613/40000)⟩, ⟨16,4,true,(719069/1000000)⟩, ⟨17,2,true,(719069/1000000)⟩, ⟨18,10,true,(733291/1000000)⟩, ⟨19,13,true,(363549/500000)⟩, ⟨20,13,true,(11456/15625)⟩, ⟨21,11,true,(199159/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(483359/1000000)), ((31/251),(232729/500000)), ((719069/1000000),(431349/500000)), ((723681/1000000),(220/251)), ((719069/1000000),(220/251)), ((719069/1000000),(220/251)), ((88279/250000),(161721/250000)), ((125813/1000000),(208637/500000)), ((214859/1000000),(710873/1000000)), ((370523/1000000),(669829/1000000)), ((889007/1000000),1), ((199159/1000000),(136363/250000)), ((31/251),(506887/1000000)), ((864759/1000000),1)]
def cutGroup3 : List Cut := [⟨0,3,true,(723681/1000000)⟩, ⟨22,2,false,(431349/500000)⟩, ⟨22,10,true,(889007/1000000)⟩, ⟨22,11,false,(136363/250000)⟩, ⟨23,13,true,(406319/500000)⟩, ⟨24,13,true,(864759/1000000)⟩, ⟨25,7,true,(125813/1000000)⟩, ⟨4,12,false,(506887/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(483359/1000000)), ((31/251),(223087/500000)), ((719069/1000000),(431349/500000)), ((723681/1000000),(220/251)), ((719069/1000000),(220/251)), ((719069/1000000),(220/251)), ((88279/250000),(632761/1000000)), ((125813/1000000),(40993/100000)), ((69857/250000),(135611/200000)), ((377439/1000000),(669829/1000000)), ((889007/1000000),1), ((199159/1000000),(136363/250000)), ((31/251),(506887/1000000)), ((864759/1000000),1)]
def cutGroup4 : List Cut := [⟨26,6,false,(632761/1000000)⟩, ⟨26,7,false,(40993/100000)⟩, ⟨27,1,false,(223087/500000)⟩, ⟨27,9,true,(377439/1000000)⟩, ⟨28,8,true,(117019/500000)⟩, ⟨5,8,false,(706317/1000000)⟩, ⟨29,8,true,(69857/250000)⟩, ⟨30,8,false,(135611/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(483359/1000000)), ((31/251),(436129/1000000)), ((719069/1000000),(431349/500000)), ((723681/1000000),(220/251)), ((719069/1000000),(431349/500000)), ((723681/1000000),(220/251)), ((370329/1000000),(632761/1000000)), ((140719/1000000),(403151/1000000)), ((30993/100000),(135611/200000)), ((377439/1000000),(656927/1000000)), ((889007/1000000),1), ((199159/1000000),(136363/250000)), ((31/251),(506887/1000000)), ((864759/1000000),1)]
def cutGroup5 : List Cut := [⟨31,8,true,(30993/100000)⟩, ⟨32,7,true,(140719/1000000)⟩, ⟨10,9,false,(656927/1000000)⟩, ⟨12,1,false,(436129/1000000)⟩, ⟨12,6,true,(370329/1000000)⟩, ⟨12,7,false,(403151/1000000)⟩, ⟨13,5,true,(723681/1000000)⟩, ⟨33,4,false,(431349/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125813/1000000),(483359/1000000)), ((124269/1000000),(436129/1000000)), ((719069/1000000),(431349/500000)), ((723681/1000000),(431349/500000)), ((723681/1000000),(431349/500000)), ((723681/1000000),(874187/1000000)), ((370329/1000000),(632761/1000000)), ((140719/1000000),(403151/1000000)), ((30993/100000),(135611/200000)), ((38773/100000),(656927/1000000)), ((889007/1000000),1), ((199159/1000000),(136363/250000)), ((124269/1000000),(506887/1000000)), ((864759/1000000),1)]
def cutGroup6 : List Cut := [⟨34,0,true,(125813/1000000)⟩, ⟨14,3,false,(874187/1000000)⟩, ⟨35,5,false,(874187/1000000)⟩, ⟨36,12,true,(124269/1000000)⟩, ⟨37,1,true,(124269/1000000)⟩, ⟨38,9,true,(38773/100000)⟩, ⟨16,3,false,(431349/500000)⟩, ⟨16,4,true,(723681/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125943/1000000),(94953/200000)), ((124291/1000000),(436129/1000000)), ((723681/1000000),(431349/500000)), ((181881/250000),(431349/500000)), ((723681/1000000),(431349/500000)), ((723681/1000000),(874187/1000000)), ((370329/1000000),(632761/1000000)), ((140719/1000000),(403151/1000000)), ((30993/100000),(135611/200000)), ((38773/100000),(656927/1000000)), ((889007/1000000),1), ((20097/100000),(268679/500000)), ((124291/1000000),(506887/1000000)), ((864759/1000000),1)]
def cutGroup7 : List Cut := [⟨17,2,true,(723681/1000000)⟩, ⟨39,0,true,(125943/1000000)⟩, ⟨40,1,true,(124291/1000000)⟩, ⟨21,11,true,(20097/100000)⟩, ⟨0,3,true,(181881/250000)⟩, ⟨1,0,false,(94953/200000)⟩, ⟨2,11,false,(268679/500000)⟩, ⟨41,12,true,(124291/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((125943/1000000),(94953/200000)), ((124291/1000000),(436129/1000000)), ((723681/1000000),(859459/1000000)), ((181881/250000),(431349/500000)), ((723681/1000000),(431349/500000)), ((723681/1000000),(437027/500000)), ((370329/1000000),(614689/1000000)), ((140719/1000000),(389229/1000000)), ((30993/100000),(135611/200000)), ((38773/100000),(656927/1000000)), ((223963/250000),1), ((20097/100000),(526131/1000000)), ((124291/1000000),(486679/1000000)), ((217823/250000),1)]
def cutGroup8 : List Cut := [⟨22,2,false,(859459/1000000)⟩, ⟨22,10,true,(223963/250000)⟩, ⟨22,11,false,(526131/1000000)⟩, ⟨24,5,false,(437027/500000)⟩, ⟨24,13,true,(217823/250000)⟩, ⟨4,12,false,(486679/1000000)⟩, ⟨26,6,false,(614689/1000000)⟩, ⟨26,7,false,(389229/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((125943/1000000),(94953/200000)), ((124291/1000000),(16321/40000)), ((723681/1000000),(859459/1000000)), ((181881/250000),(431349/500000)), ((723681/1000000),(431349/500000)), ((723681/1000000),(437027/500000)), ((18917/50000),(614689/1000000)), ((5763/40000),(376913/1000000)), ((16189/50000),(655449/1000000)), ((38773/100000),(159009/250000)), ((223963/250000),1), ((20097/100000),(526131/1000000)), ((124291/1000000),(486679/1000000)), ((217823/250000),1)]
def cutGroup9 : List Cut := [⟨27,1,false,(86951/200000)⟩, ⟨30,8,false,(655449/1000000)⟩, ⟨31,8,true,(16189/50000)⟩, ⟨32,7,true,(5763/40000)⟩, ⟨10,9,false,(159009/250000)⟩, ⟨12,1,false,(16321/40000)⟩, ⟨12,6,true,(18917/50000)⟩, ⟨12,7,false,(376913/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((126501/1000000),(94953/200000)), ((62249/500000),(16321/40000)), ((723681/1000000),(859459/1000000)), ((181881/250000),(859459/1000000)), ((723681/1000000),(859459/1000000)), ((181881/250000),(873499/1000000)), ((18917/50000),(614689/1000000)), ((5763/40000),(376913/1000000)), ((16189/50000),(655449/1000000)), ((195543/500000),(159009/250000)), ((223963/250000),1), ((20097/100000),(526131/1000000)), ((62249/500000),(486679/1000000)), ((217823/250000),1)]
def cutGroup10 : List Cut := [⟨13,5,true,(181881/250000)⟩, ⟨33,4,false,(859459/1000000)⟩, ⟨34,0,true,(126501/1000000)⟩, ⟨35,5,false,(873499/1000000)⟩, ⟨36,12,true,(62249/500000)⟩, ⟨37,1,true,(62249/500000)⟩, ⟨38,9,true,(195543/500000)⟩, ⟨16,3,false,(859459/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨16,4,true,(181881/250000)⟩, ⟨17,2,true,(181881/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  exact coordinate_bounds p hbox hs hstate21


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,4,7) true, Bracket.fact (0,8,7) true, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-81800742039/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19989245649/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((1366310857/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17196988379/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-22315969863/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-350611/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-235371380979/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-12062264977/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-138664920321/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-95419440367/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((4785693067/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (1,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-3297212979/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb14 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: tb12
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (0,8,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    exact p.entry_cap_outside (k := 1) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (2,4,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨135, false, (859459/1000000)⟩, ⟨349, false, (395376061467/500000000000)⟩, ⟨134, false, (5395528519/6250000000)⟩, ⟨345, false, (68119/250000)⟩, ⟨249, false, (437751/500000)⟩, ⟨123, false, (641987698539/1000000000000)⟩, ⟨234, false, (631668846099/1000000000000)⟩, ⟨19, false, (181774119821/500000000000)⟩, ⟨56, false, (4856565389/8000000000)⟩, ⟨15, false, (321007077041/500000000000)⟩, ⟨49, false, (399336419273/500000000000)⟩, ⟨46, false, (283578585083/500000000000)⟩, ⟨14, false, (373499/500000)⟩, ⟨13, false, (321007077041/500000000000)⟩, ⟨35, false, (859459/1000000)⟩, ⟨34, false, (402696860273/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (121969490637/1000000000000)⟩, ⟨145, true, (854471481/6250000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181881/250000)⟩, ⟨349, true, (98414661423/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (181881/250000)⟩, ⟨345, true, (140541/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (107848367327/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (181881/250000)⟩, ⟨245, true, (101992992897/500000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (45972059679/250000000000)⟩, ⟨49, true, (104652254387/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨45, true, (97303139727/500000000000)⟩, ⟨39, true, (173795101059/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (181881/250000)⟩, ⟨34, true, (347/500)⟩, ⟨29, true, (13559263927/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,1) true (859459/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((859459/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (395376061467/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((395376061467/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (5395528519/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((5395528519/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (68119/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((68119/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437751/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437751/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (641987698539/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((641987698539/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (631668846099/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((631668846099/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (181774119821/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((181774119821/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (4856565389/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((4856565389/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (321007077041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((321007077041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (399336419273/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((399336419273/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) false (283578585083/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
              [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((283578585083/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (373499/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((373499/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (321007077041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((321007077041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (859459/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((859459/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (402696860273/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((402696860273/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (121969490637/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-121969490637/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (854471481/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-854471481/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (181881/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-181881/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (98414661423/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-98414661423/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (181881/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-181881/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (140541/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-140541/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (107848367327/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-107848367327/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (181881/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-181881/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (101992992897/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-101992992897/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (45972059679/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-45972059679/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,9) true (104652254387/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-104652254387/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (97303139727/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-97303139727/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (173795101059/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-173795101059/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (181881/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-181881/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,9) true (13559263927/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-13559263927/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,7,9⟩
def clause : Clause := [[(1,[34, 79]), (-1,[37, 49]), (-1,[39, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [[(1,[27, 347]), (-1,[37, 247]), (-1,[47, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 4 5 6 7 9
def clause : Clause := [[(-1,[567, 49]), (-1,[679, 45]), (1,[579, 46]), (-1,[569, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 5 6 0 3 4 7
def clause : Clause := [[(-1,[34, 567]), (1,[347, 56]), (-1,[47, 356]), (-1,[37, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 5 6 0 4 7 9
def clause : Clause := [[(-1,[47, 569]), (1,[479, 56]), (-1,[79, 456]), (-1,[49, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (-1,[45, 367]), (1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(-1,[134]), (-1,[136]), (1,[346]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (-1,[367, 45]), (1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [[(1,[34]), (1,[14]), (-1,[13]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (0,6,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(1,[134, 79]), (-1,[149, 37]), (-1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 6 4 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,6,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,6,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (6,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (6,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 51, 46], ⟨346, false, (216697/500000)⟩⟩, ⟨.polynomial 1, [16, 51, 46], ⟨347, false, (216697/500000)⟩⟩, ⟨.polynomial 2, [54, 47, 52, 49, 17], ⟨57, true, (75711/500000)⟩⟩, ⟨.polynomial 3, [53, 47, 51, 48, 18], ⟨79, true, (56321/500000)⟩⟩, ⟨.polynomial 4, [57, 31, 55, 35, 3], ⟨13, true, (152519/500000)⟩⟩, ⟨.polynomial 4, [58, 32, 56, 36, 18], ⟨346, true, (205917/1000000)⟩⟩, ⟨.polynomial 5, [58, 33, 57, 34, 19], ⟨356, true, (210773/1000000)⟩⟩, ⟨.polynomial 6, [60, 28, 54, 37, 10], ⟨48, true, (151647/500000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (151647/500000)⟩, ⟨356, true, (210773/1000000)⟩, ⟨346, true, (205917/1000000)⟩, ⟨13, true, (152519/500000)⟩, ⟨79, true, (56321/500000)⟩, ⟨57, true, (75711/500000)⟩, ⟨347, false, (216697/500000)⟩, ⟨346, false, (216697/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [39, 29, 38, 32, 11], ⟨148, true, (294977/1000000)⟩⟩, ⟨.polynomial 8, [59, 44, 54, 48, 7], ⟨27, true, (59869/500000)⟩⟩, ⟨.polynomial 9, [28, 54, 26, 57, 27, 55, 21], ⟨579, true, (5599/50000)⟩⟩, ⟨.polynomial 10, [6, 47, 38, 68, 62, 48, 17], ⟨16, true, (1931/10000)⟩⟩, ⟨.polynomial 11, [63, 47, 38, 69, 62, 48, 18], ⟨67, true, (47923/500000)⟩⟩, ⟨.polynomial 12, [66, 32, 42, 56, 61, 37, 13], ⟨49, true, (107307/500000)⟩⟩, ⟨.polynomial 13, [67, 32, 59, 7, 64, 37, 22], ⟨347, true, (194661/1000000)⟩⟩, ⟨.polynomial 14, [60, 32, 11, 38, 1, 33, 23], ⟨479, true, (393/4000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (393/4000)⟩, ⟨347, true, (194661/1000000)⟩, ⟨49, true, (107307/500000)⟩, ⟨67, true, (47923/500000)⟩, ⟨16, true, (1931/10000)⟩, ⟨579, true, (5599/50000)⟩, ⟨27, true, (59869/500000)⟩, ⟨148, true, (294977/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [69, 34, 48, 3, 63, 42, 30], ⟨467, true, (55913/500000)⟩⟩, ⟨.polynomial 16, [7, 62, 52], ⟨24, true, (152869/500000)⟩⟩, ⟨.polynomial 17, [32, 69, 11], ⟨56, false, (277843/500000)⟩⟩, ⟨.polynomial 18, [70, 7, 46], ⟨13, true, (3791/10000)⟩⟩, ⟨.polynomial 19, [71, 7, 46], ⟨37, true, (140923/500000)⟩⟩, ⟨.polynomial 20, [66, 8, 4], ⟨46, true, (4698/15625)⟩⟩, ⟨.polynomial 21, [19, 9, 40], ⟨56, true, (85067/250000)⟩⟩, ⟨.polynomial 22, [63, 59, 17], ⟨234, true, (391917/1000000)⟩⟩]
def state2 : List Endpoint := [⟨234, true, (391917/1000000)⟩, ⟨56, true, (85067/250000)⟩, ⟨46, true, (4698/15625)⟩, ⟨37, true, (140923/500000)⟩, ⟨13, true, (3791/10000)⟩, ⟨56, false, (277843/500000)⟩, ⟨24, true, (152869/500000)⟩, ⟨467, true, (55913/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [55, 23, 51], ⟨146, true, (38713/100000)⟩⟩, ⟨.polynomial 24, [8, 9, 41], ⟨469, true, (75769/250000)⟩⟩, ⟨.polynomial 25, [44, 15, 42], ⟨569, true, (14899/50000)⟩⟩, ⟨.polynomial 26, [0, 8], ⟨59, true, (136119/1000000)⟩⟩, ⟨.polynomial 27, [4], ⟨123, true, (391917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,4, true⟩, [44, 23, 7, 80, 44], ⟨346, false, (205861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [45, 15, 75, 9, 82, 77], ⟨57, true, (15211/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [46, 16, 76, 10, 79, 17], ⟨79, true, (2881/25000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (2881/25000)⟩, ⟨57, true, (15211/100000)⟩, ⟨346, false, (205861/500000)⟩, ⟨123, true, (391917/1000000)⟩, ⟨59, true, (136119/1000000)⟩, ⟨569, true, (14899/50000)⟩, ⟨469, true, (75769/250000)⟩, ⟨146, true, (38713/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [46, 25, 9, 83, 47, 79], ⟨46, false, (499673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [47, 26, 10, 84, 43, 34, 53], ⟨469, false, (174763/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, true⟩, [47, 61, 22, 85, 46, 36], ⟨146, false, (180347/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [48, 62, 23, 86, 27, 65, 26], ⟨468, true, (1909/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [49, 63, 24, 87, 45, 36], ⟨156, false, (703463/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 4,9, false⟩, [4, 20, 24, 82, 23, 11], ⟨479, true, (104439/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [5, 21, 25, 83, 10, 58, 11], ⟨579, true, (140801/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [20, 57, 26, 8, 92, 71, 33], ⟨347, true, (251063/1000000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (251063/1000000)⟩, ⟨579, true, (140801/1000000)⟩, ⟨479, true, (104439/1000000)⟩, ⟨156, false, (703463/1000000)⟩, ⟨468, true, (1909/12500)⟩, ⟨146, false, (180347/250000)⟩, ⟨469, false, (174763/250000)⟩, ⟨46, false, (499673/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [21, 58, 27, 9, 32, 61, 4], ⟨478, true, (72271/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [47, 35, 77, 81, 12, 78], ⟨126, true, (82407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [47, 69, 0, 82, 80, 74, 66], ⟨456, true, (73721/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [9, 59, 5, 26, 25, 98, 97], ⟨27, true, (123777/1000000)⟩⟩, ⟨.polynomial 28, [0, 89, 79], ⟨24, true, (309777/1000000)⟩⟩, ⟨.polynomial 29, [90, 86, 4], ⟨48, true, (165271/500000)⟩⟩, ⟨.polynomial 30, [64, 7, 62], ⟨569, true, (326801/1000000)⟩⟩, ⟨.polynomial 31, [27, 66, 89, 75, 56], ⟨139, true, (160301/1000000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (160301/1000000)⟩, ⟨569, true, (326801/1000000)⟩, ⟨48, true, (165271/500000)⟩, ⟨24, true, (309777/1000000)⟩, ⟨27, true, (123777/1000000)⟩, ⟨456, true, (73721/500000)⟩, ⟨126, true, (82407/500000)⟩, ⟨478, true, (72271/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨139, true, (160301/1000000)⟩, ⟨569, true, (326801/1000000)⟩, ⟨48, true, (165271/500000)⟩, ⟨24, true, (309777/1000000)⟩, ⟨456, true, (73721/500000)⟩, ⟨347, true, (251063/1000000)⟩, ⟨156, false, (703463/1000000)⟩, ⟨146, false, (180347/250000)⟩, ⟨46, false, (499673/1000000)⟩, ⟨79, true, (2881/25000)⟩, ⟨57, true, (15211/100000)⟩, ⟨346, false, (205861/500000)⟩, ⟨146, true, (38713/100000)⟩, ⟨234, true, (391917/1000000)⟩, ⟨37, true, (140923/500000)⟩, ⟨13, true, (3791/10000)⟩, ⟨56, false, (277843/500000)⟩, ⟨49, true, (107307/500000)⟩, ⟨148, true, (294977/1000000)⟩, ⟨356, true, (210773/1000000)⟩, ⟨346, true, (205917/1000000)⟩, ⟨135, false, (859459/1000000)⟩, ⟨349, false, (395376061467/500000000000)⟩, ⟨134, false, (5395528519/6250000000)⟩, ⟨249, false, (437751/500000)⟩, ⟨123, false, (641987698539/1000000000000)⟩, ⟨234, false, (631668846099/1000000000000)⟩, ⟨19, false, (181774119821/500000000000)⟩, ⟨15, false, (321007077041/500000000000)⟩, ⟨49, false, (399336419273/500000000000)⟩, ⟨13, false, (321007077041/500000000000)⟩, ⟨35, false, (859459/1000000)⟩, ⟨34, false, (402696860273/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (854471481/6250000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181881/250000)⟩, ⟨349, true, (98414661423/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (181881/250000)⟩, ⟨345, true, (140541/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (107848367327/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (181881/250000)⟩, ⟨245, true, (101992992897/500000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (97303139727/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (181881/250000)⟩, ⟨34, true, (347/500)⟩, ⟨29, true, (13559263927/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 8, 11, 13, 15, 16, 17, 18, 23, 24, 27, 28, 29, 34, 39, 41, 42, 48, 49, 50, 52, 53, 54, 55, 57, 58, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 95, 97, 99, 100, 101, 102, 103, 104, 106] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [46, 35, 0, 39, 21], ⟨149, true, (52111/500000)⟩⟩, ⟨.polynomial 33, [53, 62, 13, 68, 52, 16, 33], ⟨126, true, (34497/200000)⟩⟩, ⟨.polynomial 34, [21, 60, 36, 65, 43, 61, 10], ⟨357, true, (102309/500000)⟩⟩, ⟨.polynomial 10, [18, 54, 45, 6, 64, 55, 29], ⟨16, true, (41707/200000)⟩⟩, ⟨.polynomial 11, [65, 54, 45, 7, 18, 55, 30], ⟨67, true, (25199/250000)⟩⟩, ⟨.polynomial 14, [63, 6, 14, 9, 22, 39, 21], ⟨479, true, (30297/250000)⟩⟩, ⟨.polynomial 15, [69, 40, 53, 1, 65, 47, 37], ⟨467, true, (28159/250000)⟩⟩, ⟨.polynomial 35, [59, 40, 6, 55, 56, 0, 31], ⟨167, true, (102227/1000000)⟩⟩]
def state6 : List Endpoint := [⟨167, true, (102227/1000000)⟩, ⟨467, true, (28159/250000)⟩, ⟨479, true, (30297/250000)⟩, ⟨67, true, (25199/250000)⟩, ⟨16, true, (41707/200000)⟩, ⟨357, true, (102309/500000)⟩, ⟨126, true, (34497/200000)⟩, ⟨149, true, (52111/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [40, 23, 54], ⟨14, true, (30123/100000)⟩⟩, ⟨.polynomial 37, [40, 24, 52], ⟨15, true, (49433/200000)⟩⟩, ⟨.polynomial 18, [71, 6, 52], ⟨13, true, (78907/200000)⟩⟩, ⟨.polynomial 19, [72, 6, 52], ⟨37, true, (71699/250000)⟩⟩, ⟨.polynomial 20, [70, 7, 5], ⟨46, true, (4788/15625)⟩⟩, ⟨.polynomial 21, [23, 8, 47], ⟨56, true, (172953/500000)⟩⟩, ⟨.polynomial 23, [60, 25, 56], ⟨146, true, (204401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,4, true⟩, [47, 35, 2, 76, 47], ⟨346, false, (202981/500000)⟩⟩]
def state7 : List Endpoint := [⟨346, false, (202981/500000)⟩, ⟨146, true, (204401/500000)⟩, ⟨56, true, (172953/500000)⟩, ⟨46, true, (4788/15625)⟩, ⟨37, true, (71699/250000)⟩, ⟨13, true, (78907/200000)⟩, ⟨15, true, (49433/200000)⟩, ⟨14, true, (30123/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [48, 21, 74, 4, 78, 75], ⟨57, true, (76653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [49, 22, 75, 5, 8, 63], ⟨147, true, (177909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [49, 37, 4, 79, 47, 40, 54], ⟨469, false, (699/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [50, 16, 2, 7, 8, 9], ⟨17, true, (38213/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 17, 3, 8, 77, 20, 55], ⟨179, true, (26251/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [51, 63, 17, 82, 23, 66, 39], ⟨468, true, (156667/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [38, 56, 17, 5, 85, 69, 42], ⟨347, true, (62801/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [39, 57, 18, 6, 25, 60, 1], ⟨478, true, (1879/12500)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (1879/12500)⟩, ⟨347, true, (62801/250000)⟩, ⟨468, true, (156667/1000000)⟩, ⟨179, true, (26251/250000)⟩, ⟨17, true, (38213/250000)⟩, ⟨469, false, (699/1000)⟩, ⟨147, true, (177909/1000000)⟩, ⟨57, true, (76653/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [49, 66, 22, 79, 77, 71, 63], ⟨456, true, (4609/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 17, 18, 7, 61, 60, 26], ⟨579, true, (7533/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [7, 59, 20, 19, 29, 91, 90], ⟨27, true, (24867/200000)⟩⟩, ⟨.polynomial 38, [23, 54], ⟨69, true, (83773/500000)⟩⟩, ⟨.polynomial 28, [1, 86, 78], ⟨24, true, (62067/200000)⟩⟩, ⟨.polynomial 39, [90, 1, 69], ⟨39, true, (176773/500000)⟩⟩, ⟨.polynomial 29, [88, 86, 6], ⟨48, true, (1051/3125)⟩⟩, ⟨.polynomial 40, [14, 26, 65], ⟨56, true, (173551/500000)⟩⟩]
def state9 : List Endpoint := [⟨56, true, (173551/500000)⟩, ⟨48, true, (1051/3125)⟩, ⟨39, true, (176773/500000)⟩, ⟨24, true, (62067/200000)⟩, ⟨69, true, (83773/500000)⟩, ⟨27, true, (24867/200000)⟩, ⟨579, true, (7533/50000)⟩, ⟨456, true, (4609/31250)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 30, [66, 6, 65], ⟨569, true, (16833/50000)⟩⟩, ⟨.polynomial 31, [22, 68, 90, 76, 61], ⟨139, true, (162537/1000000)⟩⟩, ⟨.polynomial 32, [80, 69, 0, 73, 55], ⟨149, true, (52289/500000)⟩⟩, ⟨.polynomial 33, [87, 96, 20, 102, 86, 24, 67], ⟨126, true, (17677/100000)⟩⟩, ⟨.polynomial 41, [1, 24, 2, 94, 80, 16, 59], ⟨79, true, (3811/31250)⟩⟩, ⟨.polynomial 10, [26, 88, 79, 8, 98, 89, 63], ⟨16, true, (210889/1000000)⟩⟩, ⟨.polynomial 11, [99, 88, 79, 9, 26, 89, 64], ⟨67, true, (101607/1000000)⟩⟩, ⟨.polynomial 42, [82, 97, 29, 16, 28, 77, 70], ⟨147, true, (193657/1000000)⟩⟩]
def state10 : List Endpoint := [⟨147, true, (193657/1000000)⟩, ⟨67, true, (101607/1000000)⟩, ⟨16, true, (210889/1000000)⟩, ⟨79, true, (3811/31250)⟩, ⟨126, true, (17677/100000)⟩, ⟨149, true, (52289/500000)⟩, ⟨139, true, (162537/1000000)⟩, ⟨569, true, (16833/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨147, true, (193657/1000000)⟩, ⟨67, true, (101607/1000000)⟩, ⟨16, true, (210889/1000000)⟩, ⟨79, true, (3811/31250)⟩, ⟨126, true, (17677/100000)⟩, ⟨149, true, (52289/500000)⟩, ⟨139, true, (162537/1000000)⟩, ⟨569, true, (16833/50000)⟩, ⟨56, true, (173551/500000)⟩, ⟨48, true, (1051/3125)⟩, ⟨39, true, (176773/500000)⟩, ⟨24, true, (62067/200000)⟩, ⟨579, true, (7533/50000)⟩, ⟨456, true, (4609/31250)⟩, ⟨347, true, (62801/250000)⟩, ⟨179, true, (26251/250000)⟩, ⟨57, true, (76653/500000)⟩, ⟨346, false, (202981/500000)⟩, ⟨13, true, (78907/200000)⟩, ⟨15, true, (49433/200000)⟩, ⟨357, true, (102309/500000)⟩, ⟨156, false, (703463/1000000)⟩, ⟨146, false, (180347/250000)⟩, ⟨234, true, (391917/1000000)⟩, ⟨56, false, (277843/500000)⟩, ⟨148, true, (294977/1000000)⟩, ⟨356, true, (210773/1000000)⟩, ⟨346, true, (205917/1000000)⟩, ⟨135, false, (859459/1000000)⟩, ⟨349, false, (395376061467/500000000000)⟩, ⟨249, false, (437751/500000)⟩, ⟨123, false, (641987698539/1000000000000)⟩, ⟨234, false, (631668846099/1000000000000)⟩, ⟨19, false, (181774119821/500000000000)⟩, ⟨15, false, (321007077041/500000000000)⟩, ⟨49, false, (399336419273/500000000000)⟩, ⟨13, false, (321007077041/500000000000)⟩, ⟨35, false, (859459/1000000)⟩, ⟨34, false, (402696860273/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (854471481/6250000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181881/250000)⟩, ⟨349, true, (98414661423/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (181881/250000)⟩, ⟨345, true, (140541/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (107848367327/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (181881/250000)⟩, ⟨245, true, (101992992897/500000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (97303139727/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (181881/250000)⟩, ⟨34, true, (347/500)⟩, ⟨29, true, (13559263927/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 19, 23, 24, 29, 30, 37, 46, 47, 53, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [69, 41, 50, 19, 10, 45, 28], ⟨49, true, (3821/15625)⟩⟩, ⟨.polynomial 14, [65, 8, 4, 14, 0, 41, 25], ⟨479, true, (64819/500000)⟩⟩, ⟨.polynomial 15, [71, 42, 55, 3, 67, 49, 39], ⟨467, true, (112769/1000000)⟩⟩, ⟨.polynomial 35, [61, 42, 8, 57, 58, 0, 33], ⟨167, true, (102281/1000000)⟩⟩, ⟨.polynomial 43, [23, 43, 6, 16, 12, 19, 25], ⟨79, true, (32413/250000)⟩⟩, ⟨.polynomial 37, [42, 23, 54], ⟨15, true, (1313/5000)⟩⟩, ⟨.polynomial 18, [73, 8, 54], ⟨13, true, (396889/1000000)⟩⟩, ⟨.polynomial 19, [74, 8, 54], ⟨37, true, (287607/1000000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (287607/1000000)⟩, ⟨13, true, (396889/1000000)⟩, ⟨15, true, (1313/5000)⟩, ⟨79, true, (32413/250000)⟩, ⟨167, true, (102281/1000000)⟩, ⟨467, true, (112769/1000000)⟩, ⟨479, true, (64819/500000)⟩, ⟨49, true, (3821/15625)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [24, 9, 48], ⟨56, true, (347913/1000000)⟩⟩, ⟨.polynomial 23, [61, 26, 57], ⟨146, true, (207281/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [48, 24, 74, 2, 78, 75], ⟨57, true, (76751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [49, 25, 75, 3, 48, 64], ⟨357, false, (80623/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [49, 38, 3, 79, 47, 41, 54], ⟨469, false, (698981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [50, 33, 2, 5, 76, 19, 54], ⟨179, true, (105419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [50, 62, 16, 81, 23, 65, 39], ⟨468, true, (2461/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [39, 55, 16, 4, 84, 68, 42], ⟨347, true, (251227/1000000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (251227/1000000)⟩, ⟨468, true, (2461/15625)⟩, ⟨179, true, (105419/1000000)⟩, ⟨469, false, (698981/1000000)⟩, ⟨357, false, (80623/200000)⟩, ⟨57, true, (76751/500000)⟩, ⟨146, true, (207281/500000)⟩, ⟨56, true, (347913/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [40, 56, 17, 5, 25, 59, 1], ⟨478, true, (7577/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 65, 21, 78, 76, 70, 62], ⟨456, true, (147513/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 14, 15, 18, 60, 59, 25], ⟨579, true, (15841/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [6, 58, 17, 16, 30, 90, 89], ⟨27, true, (124413/1000000)⟩⟩, ⟨.polynomial 38, [22, 53], ⟨69, true, (169437/1000000)⟩⟩, ⟨.polynomial 28, [1, 85, 77], ⟨24, true, (310413/1000000)⟩⟩, ⟨.polynomial 39, [89, 1, 68], ⟨39, true, (355437/1000000)⟩⟩, ⟨.polynomial 29, [87, 85, 6], ⟨48, true, (16877/50000)⟩⟩]
def state13 : List Endpoint := [⟨48, true, (16877/50000)⟩, ⟨39, true, (355437/1000000)⟩, ⟨24, true, (310413/1000000)⟩, ⟨69, true, (169437/1000000)⟩, ⟨27, true, (124413/1000000)⟩, ⟨579, true, (15841/100000)⟩, ⟨456, true, (147513/1000000)⟩, ⟨478, true, (7577/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [13, 25, 64], ⟨56, true, (348109/1000000)⟩⟩, ⟨.polynomial 30, [65, 6, 64], ⟨569, true, (34441/100000)⟩⟩, ⟨.polynomial 31, [19, 67, 89, 75, 60], ⟨139, true, (81439/500000)⟩⟩, ⟨.polynomial 32, [79, 68, 0, 72, 55], ⟨149, true, (13079/125000)⟩⟩, ⟨.polynomial 44, [20, 68, 17, 75, 16], ⟨67, true, (20353/200000)⟩⟩, ⟨.polynomial 33, [87, 96, 19, 102, 86, 22, 67], ⟨126, true, (177707/1000000)⟩⟩, ⟨.polynomial 10, [23, 87, 78, 8, 97, 88, 62], ⟨16, true, (13203/62500)⟩⟩, ⟨.polynomial 42, [80, 95, 25, 15, 24, 75, 68], ⟨147, true, (19843/100000)⟩⟩]
def state14 : List Endpoint := [⟨147, true, (19843/100000)⟩, ⟨16, true, (13203/62500)⟩, ⟨126, true, (177707/1000000)⟩, ⟨67, true, (20353/200000)⟩, ⟨149, true, (13079/125000)⟩, ⟨139, true, (81439/500000)⟩, ⟨569, true, (34441/100000)⟩, ⟨56, true, (348109/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨147, true, (19843/100000)⟩, ⟨16, true, (13203/62500)⟩, ⟨126, true, (177707/1000000)⟩, ⟨67, true, (20353/200000)⟩, ⟨149, true, (13079/125000)⟩, ⟨569, true, (34441/100000)⟩, ⟨56, true, (348109/1000000)⟩, ⟨48, true, (16877/50000)⟩, ⟨39, true, (355437/1000000)⟩, ⟨24, true, (310413/1000000)⟩, ⟨579, true, (15841/100000)⟩, ⟨456, true, (147513/1000000)⟩, ⟨347, true, (251227/1000000)⟩, ⟨179, true, (105419/1000000)⟩, ⟨57, true, (76751/500000)⟩, ⟨13, true, (396889/1000000)⟩, ⟨15, true, (1313/5000)⟩, ⟨79, true, (32413/250000)⟩, ⟨357, true, (102309/500000)⟩, ⟨156, false, (703463/1000000)⟩, ⟨146, false, (180347/250000)⟩, ⟨234, true, (391917/1000000)⟩, ⟨56, false, (277843/500000)⟩, ⟨148, true, (294977/1000000)⟩, ⟨356, true, (210773/1000000)⟩, ⟨346, true, (205917/1000000)⟩, ⟨135, false, (859459/1000000)⟩, ⟨349, false, (395376061467/500000000000)⟩, ⟨249, false, (437751/500000)⟩, ⟨123, false, (641987698539/1000000000000)⟩, ⟨234, false, (631668846099/1000000000000)⟩, ⟨19, false, (181774119821/500000000000)⟩, ⟨15, false, (321007077041/500000000000)⟩, ⟨49, false, (399336419273/500000000000)⟩, ⟨13, false, (321007077041/500000000000)⟩, ⟨35, false, (859459/1000000)⟩, ⟨34, false, (402696860273/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (854471481/6250000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181881/250000)⟩, ⟨349, true, (98414661423/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (181881/250000)⟩, ⟨345, true, (140541/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (107848367327/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (181881/250000)⟩, ⟨245, true, (101992992897/500000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (97303139727/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (181881/250000)⟩, ⟨34, true, (347/500)⟩, ⟨29, true, (13559263927/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 16, 18, 21, 25, 26, 27, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 12, [67, 39, 48, 16, 8, 43, 26], ⟨49, true, (125957/500000)⟩⟩, ⟨.polynomial 14, [63, 6, 18, 12, 0, 39, 23], ⟨479, true, (67109/500000)⟩⟩, ⟨.polynomial 15, [69, 40, 53, 5, 65, 47, 37], ⟨467, true, (56397/500000)⟩⟩, ⟨.polynomial 35, [59, 40, 7, 55, 56, 0, 31], ⟨167, true, (10229/100000)⟩⟩, ⟨.polynomial 43, [20, 41, 5, 14, 10, 17, 23], ⟨79, true, (134453/1000000)⟩⟩, ⟨.polynomial 37, [40, 20, 52], ⟨15, true, (132477/500000)⟩⟩, ⟨.polynomial 18, [71, 7, 52], ⟨13, true, (6207/15625)⟩⟩, ⟨.polynomial 19, [72, 10, 52], ⟨37, true, (57553/200000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (57553/200000)⟩, ⟨13, true, (6207/15625)⟩, ⟨15, true, (132477/500000)⟩, ⟨79, true, (134453/1000000)⟩, ⟨167, true, (10229/100000)⟩, ⟨467, true, (56397/500000)⟩, ⟨479, true, (67109/500000)⟩, ⟨49, true, (125957/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [22, 11, 46], ⟨56, true, (348267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [45, 21, 71, 1, 75, 72], ⟨57, true, (7677/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [46, 22, 72, 2, 45, 61], ⟨357, false, (402919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [46, 35, 2, 76, 44, 38, 51], ⟨469, false, (349489/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [46, 58, 13, 77, 19, 61, 35], ⟨468, true, (1971/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [35, 51, 16, 3, 80, 64, 38], ⟨347, true, (7851/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 52, 17, 4, 21, 55, 1], ⟨478, true, (151797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [44, 61, 17, 74, 72, 66, 58], ⟨456, true, (147519/1000000)⟩⟩]
def state16 : List Endpoint := [⟨456, true, (147519/1000000)⟩, ⟨478, true, (151797/1000000)⟩, ⟨347, true, (7851/31250)⟩, ⟨468, true, (1971/12500)⟩, ⟨469, false, (349489/500000)⟩, ⟨357, false, (402919/1000000)⟩, ⟨57, true, (7677/50000)⟩, ⟨56, true, (348267/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [36, 12, 13, 16, 56, 55, 21], ⟨579, true, (81077/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [5, 54, 15, 14, 26, 86, 85], ⟨27, true, (15553/125000)⟩⟩, ⟨.polynomial 38, [19, 49], ⟨69, true, (84863/500000)⟩⟩, ⟨.polynomial 28, [1, 81, 73], ⟨24, true, (38803/125000)⟩⟩, ⟨.polynomial 39, [85, 1, 64], ⟨39, true, (177863/500000)⟩⟩, ⟨.polynomial 29, [83, 81, 6], ⟨48, true, (337797/1000000)⟩⟩, ⟨.polynomial 30, [60, 5, 59], ⟨569, true, (174077/500000)⟩⟩, ⟨.polynomial 31, [16, 62, 84, 70, 55], ⟨139, true, (16293/100000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (16293/100000)⟩, ⟨569, true, (174077/500000)⟩, ⟨48, true, (337797/1000000)⟩, ⟨39, true, (177863/500000)⟩, ⟨24, true, (38803/125000)⟩, ⟨69, true, (84863/500000)⟩, ⟨27, true, (15553/125000)⟩, ⟨579, true, (81077/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨139, true, (16293/100000)⟩, ⟨569, true, (174077/500000)⟩, ⟨48, true, (337797/1000000)⟩, ⟨39, true, (177863/500000)⟩, ⟨24, true, (38803/125000)⟩, ⟨456, true, (147519/1000000)⟩, ⟨347, true, (7851/31250)⟩, ⟨357, false, (402919/1000000)⟩, ⟨57, true, (7677/50000)⟩, ⟨37, true, (57553/200000)⟩, ⟨13, true, (6207/15625)⟩, ⟨15, true, (132477/500000)⟩, ⟨79, true, (134453/1000000)⟩, ⟨357, true, (102309/500000)⟩, ⟨146, false, (180347/250000)⟩, ⟨234, true, (391917/1000000)⟩, ⟨56, false, (277843/500000)⟩, ⟨148, true, (294977/1000000)⟩, ⟨356, true, (210773/1000000)⟩, ⟨346, true, (205917/1000000)⟩, ⟨135, false, (859459/1000000)⟩, ⟨349, false, (395376061467/500000000000)⟩, ⟨249, false, (437751/500000)⟩, ⟨234, false, (631668846099/1000000000000)⟩, ⟨15, false, (321007077041/500000000000)⟩, ⟨49, false, (399336419273/500000000000)⟩, ⟨13, false, (321007077041/500000000000)⟩, ⟨35, false, (859459/1000000)⟩, ⟨34, false, (402696860273/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (854471481/6250000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181881/250000)⟩, ⟨349, true, (98414661423/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (181881/250000)⟩, ⟨345, true, (140541/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (107848367327/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (181881/250000)⟩, ⟨237, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (97303139727/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (181881/250000)⟩, ⟨34, true, (347/500)⟩, ⟨29, true, (13559263927/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 8, 10, 13, 14, 16, 17, 18, 19, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [41, 31, 0, 35, 20], ⟨149, true, (104641/1000000)⟩⟩, ⟨.polynomial 44, [10, 31, 9, 37, 8], ⟨67, true, (5093/50000)⟩⟩, ⟨.polynomial 10, [12, 48, 39, 6, 56, 49, 25], ⟨16, true, (105651/500000)⟩⟩, ⟨.polynomial 42, [41, 54, 14, 9, 13, 37, 30], ⟨147, true, (99579/500000)⟩⟩, ⟨.polynomial 12, [60, 35, 43, 15, 7, 39, 24], ⟨49, true, (253039/1000000)⟩⟩, ⟨.polynomial 14, [56, 6, 17, 10, 0, 35, 21], ⟨479, true, (136309/1000000)⟩⟩, ⟨.polynomial 15, [62, 36, 48, 4, 58, 42, 33], ⟨467, true, (11281/100000)⟩⟩, ⟨.polynomial 35, [54, 36, 6, 50, 51, 0, 29], ⟨167, true, (25573/250000)⟩⟩]
def state18 : List Endpoint := [⟨167, true, (25573/250000)⟩, ⟨467, true, (11281/100000)⟩, ⟨479, true, (136309/1000000)⟩, ⟨49, true, (253039/1000000)⟩, ⟨147, true, (99579/500000)⟩, ⟨16, true, (105651/500000)⟩, ⟨67, true, (5093/50000)⟩, ⟨149, true, (104641/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 37, [35, 18, 46], ⟨15, true, (265313/1000000)⟩⟩, ⟨.polynomial 18, [63, 6, 46], ⟨13, true, (198651/500000)⟩⟩, ⟨.polynomial 19, [64, 8, 46], ⟨37, true, (14393/50000)⟩⟩, ⟨.polynomial 21, [19, 9, 41], ⟨56, true, (871/2500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [40, 18, 63, 1, 67, 64], ⟨57, true, (153563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [41, 19, 64, 2, 40, 55], ⟨357, false, (402801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [41, 32, 2, 68, 39, 35, 46], ⟨469, false, (698977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [41, 52, 12, 69, 17, 55, 32], ⟨468, true, (78859/500000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (78859/500000)⟩, ⟨469, false, (698977/1000000)⟩, ⟨357, false, (402801/1000000)⟩, ⟨57, true, (153563/1000000)⟩, ⟨56, true, (871/2500)⟩, ⟨37, true, (14393/50000)⟩, ⟨13, true, (198651/500000)⟩, ⟨15, true, (265313/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [32, 46, 14, 3, 72, 58, 35], ⟨347, true, (125617/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [33, 47, 15, 4, 19, 50, 1], ⟨478, true, (75927/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 10, 11, 14, 50, 49, 19], ⟨579, true, (163441/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [4, 48, 13, 12, 23, 77, 76], ⟨27, true, (62213/500000)⟩⟩, ⟨.polynomial 28, [0, 71, 65], ⟨24, true, (155213/500000)⟩⟩, ⟨.polynomial 29, [72, 70, 3], ⟨48, true, (168927/500000)⟩⟩, ⟨.polynomial 30, [52, 3, 51], ⟨569, true, (349441/1000000)⟩⟩, ⟨.polynomial 31, [13, 54, 73, 61, 47], ⟨139, true, (81469/500000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (81469/500000)⟩, ⟨569, true, (349441/1000000)⟩, ⟨48, true, (168927/500000)⟩, ⟨24, true, (155213/500000)⟩, ⟨27, true, (62213/500000)⟩, ⟨579, true, (163441/1000000)⟩, ⟨478, true, (75927/500000)⟩, ⟨347, true, (125617/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨139, true, (81469/500000)⟩, ⟨569, true, (349441/1000000)⟩, ⟨48, true, (168927/500000)⟩, ⟨24, true, (155213/500000)⟩, ⟨347, true, (125617/500000)⟩, ⟨357, false, (402801/1000000)⟩, ⟨57, true, (153563/1000000)⟩, ⟨37, true, (14393/50000)⟩, ⟨13, true, (198651/500000)⟩, ⟨15, true, (265313/1000000)⟩, ⟨357, true, (102309/500000)⟩, ⟨146, false, (180347/250000)⟩, ⟨234, true, (391917/1000000)⟩, ⟨56, false, (277843/500000)⟩, ⟨148, true, (294977/1000000)⟩, ⟨346, true, (205917/1000000)⟩, ⟨135, false, (859459/1000000)⟩, ⟨249, false, (437751/500000)⟩, ⟨234, false, (631668846099/1000000000000)⟩, ⟨13, false, (321007077041/500000000000)⟩, ⟨35, false, (859459/1000000)⟩, ⟨34, false, (402696860273/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (854471481/6250000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181881/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (181881/250000)⟩, ⟨345, true, (140541/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (107848367327/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (181881/250000)⟩, ⟨237, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (97303139727/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (181881/250000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 7, 10, 11, 13, 14, 15, 37, 38, 39, 40, 41, 43, 44, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [33, 24, 0, 28, 16], ⟨149, true, (52321/500000)⟩⟩, ⟨.polynomial 44, [8, 24, 7, 30, 6], ⟨67, true, (101917/1000000)⟩⟩, ⟨.polynomial 10, [10, 39, 32, 5, 47, 40, 20], ⟨16, true, (21131/100000)⟩⟩, ⟨.polynomial 42, [34, 45, 12, 7, 11, 30, 23], ⟨147, true, (19927/100000)⟩⟩, ⟨.polynomial 15, [51, 27, 38, 2, 47, 33, 24], ⟨467, true, (112819/1000000)⟩⟩, ⟨.polynomial 35, [43, 27, 4, 40, 41, 0, 22], ⟨167, true, (51147/500000)⟩⟩, ⟨.polynomial 37, [26, 14, 37], ⟨15, true, (265367/1000000)⟩⟩, ⟨.polynomial 18, [52, 4, 37], ⟨13, true, (39731/100000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (39731/100000)⟩, ⟨15, true, (265367/1000000)⟩, ⟨167, true, (51147/500000)⟩, ⟨467, true, (112819/1000000)⟩, ⟨147, true, (19927/100000)⟩, ⟨16, true, (21131/100000)⟩, ⟨67, true, (101917/1000000)⟩, ⟨149, true, (52321/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [53, 6, 37], ⟨37, true, (287917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [30, 13, 51, 0, 55, 52], ⟨57, true, (153577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [31, 14, 52, 1, 30, 44], ⟨357, false, (40273/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [30, 41, 8, 56, 13, 43, 25], ⟨468, true, (78863/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [25, 35, 10, 2, 59, 46, 27], ⟨347, true, (62809/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [26, 36, 11, 3, 15, 39, 1], ⟨478, true, (151867/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 8, 9, 10, 39, 38, 15], ⟨579, true, (163837/1000000)⟩⟩, ⟨.polynomial 29, [57, 55, 1], ⟨48, true, (337867/1000000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (337867/1000000)⟩, ⟨579, true, (163837/1000000)⟩, ⟨478, true, (151867/1000000)⟩, ⟨347, true, (62809/250000)⟩, ⟨468, true, (78863/500000)⟩, ⟨357, false, (40273/100000)⟩, ⟨57, true, (153577/1000000)⟩, ⟨37, true, (287917/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [39, 1, 38], ⟨569, true, (349837/1000000)⟩⟩, ⟨.polynomial 44, [8, 40, 7, 46, 6], ⟨67, true, (101951/1000000)⟩⟩, ⟨.polynomial 10, [10, 55, 48, 21, 63, 56, 36], ⟨16, true, (211311/1000000)⟩⟩, ⟨.polynomial 42, [50, 61, 12, 6, 11, 46, 39], ⟨147, true, (199287/1000000)⟩⟩, ⟨.polynomial 15, [67, 43, 54, 2, 63, 49, 40], ⟨467, true, (4513/40000)⟩⟩, ⟨.polynomial 37, [41, 13, 52], ⟨15, true, (2123/8000)⟩⟩, ⟨.polynomial 18, [67, 3, 52], ⟨13, true, (397311/1000000)⟩⟩, ⟨.polynomial 19, [68, 5, 52], ⟨37, true, (287951/1000000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (287951/1000000)⟩, ⟨13, true, (397311/1000000)⟩, ⟨15, true, (2123/8000)⟩, ⟨467, true, (4513/40000)⟩, ⟨147, true, (199287/1000000)⟩, ⟨16, true, (211311/1000000)⟩, ⟨67, true, (101951/1000000)⟩, ⟨569, true, (349837/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [45, 11, 66, 0, 70, 67], ⟨57, true, (30717/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [46, 12, 67, 1, 45, 59], ⟨357, false, (6292/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [45, 56, 7, 71, 10, 58, 40], ⟨468, true, (4929/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [40, 50, 9, 2, 74, 61, 42], ⟨347, true, (251237/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [41, 51, 10, 3, 12, 54, 1], ⟨478, true, (151871/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 23, 8, 9, 54, 53, 12], ⟨579, true, (10247/62500)⟩⟩, ⟨.polynomial 29, [72, 70, 1], ⟨48, true, (337871/1000000)⟩⟩, ⟨.polynomial 30, [54, 1, 53], ⟨569, true, (5468/15625)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (5468/15625)⟩, ⟨48, true, (337871/1000000)⟩, ⟨579, true, (10247/62500)⟩, ⟨478, true, (151871/1000000)⟩, ⟨347, true, (251237/1000000)⟩, ⟨468, true, (4929/31250)⟩, ⟨357, false, (6292/15625)⟩, ⟨57, true, (30717/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨569, true, (5468/15625)⟩, ⟨48, true, (337871/1000000)⟩, ⟨347, true, (251237/1000000)⟩, ⟨468, true, (4929/31250)⟩, ⟨357, false, (6292/15625)⟩, ⟨57, true, (30717/200000)⟩, ⟨37, true, (287951/1000000)⟩, ⟨13, true, (397311/1000000)⟩, ⟨15, true, (2123/8000)⟩, ⟨149, true, (52321/500000)⟩, ⟨24, true, (155213/500000)⟩, ⟨357, true, (102309/500000)⟩, ⟨146, false, (180347/250000)⟩, ⟨234, true, (391917/1000000)⟩, ⟨56, false, (277843/500000)⟩, ⟨148, true, (294977/1000000)⟩, ⟨346, true, (205917/1000000)⟩, ⟨249, false, (437751/500000)⟩, ⟨234, false, (631668846099/1000000000000)⟩, ⟨13, false, (321007077041/500000000000)⟩, ⟨35, false, (859459/1000000)⟩, ⟨34, false, (402696860273/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (181881/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (140541/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (107848367327/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (181881/250000)⟩, ⟨237, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (97303139727/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (181881/250000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 4, 5, 6, 7, 8, 9, 10, 31, 35, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [6, 23, 5, 28, 4], ⟨67, true, (101971/1000000)⟩⟩, ⟨.polynomial 10, [8, 36, 30, 11, 44, 37, 19], ⟨16, true, (13207/62500)⟩⟩, ⟨.polynomial 42, [32, 42, 10, 4, 9, 29, 22], ⟨147, true, (19929/100000)⟩⟩, ⟨.polynomial 15, [48, 26, 35, 2, 44, 31, 23], ⟨467, true, (28207/250000)⟩⟩, ⟨.polynomial 35, [40, 26, 13, 37, 38, 0, 21], ⟨167, true, (20459/200000)⟩⟩, ⟨.polynomial 18, [48, 3, 34], ⟨13, true, (6208/15625)⟩⟩, ⟨.polynomial 19, [49, 5, 34], ⟨37, true, (287971/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [28, 9, 47, 0, 51, 48], ⟨57, true, (15359/100000)⟩⟩]
def state25 : List Endpoint := [⟨57, true, (15359/100000)⟩, ⟨37, true, (287971/1000000)⟩, ⟨13, true, (6208/15625)⟩, ⟨167, true, (20459/200000)⟩, ⟨467, true, (28207/250000)⟩, ⟨147, true, (19929/100000)⟩, ⟨16, true, (13207/62500)⟩, ⟨67, true, (101971/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [29, 10, 48, 1, 28, 40], ⟨357, false, (402663/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [23, 32, 8, 1, 54, 41, 25], ⟨347, true, (125619/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [24, 33, 9, 2, 11, 36, 13], ⟨478, true, (2373/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 6, 7, 8, 36, 35, 11], ⟨579, true, (32797/200000)⟩⟩, ⟨.polynomial 29, [52, 50, 1], ⟨48, true, (21117/62500)⟩⟩, ⟨.polynomial 30, [36, 1, 35], ⟨569, true, (69997/200000)⟩⟩, ⟨.polynomial 44, [7, 37, 6, 42, 5], ⟨67, true, (101983/1000000)⟩⟩, ⟨.polynomial 15, [60, 38, 47, 0, 56, 43, 35], ⟨467, true, (11283/100000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (11283/100000)⟩, ⟨67, true, (101983/1000000)⟩, ⟨569, true, (69997/200000)⟩, ⟨48, true, (21117/62500)⟩, ⟨579, true, (32797/200000)⟩, ⟨478, true, (2373/15625)⟩, ⟨347, true, (125619/500000)⟩, ⟨357, false, (402663/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [59, 1, 44], ⟨37, true, (287983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [38, 7, 57, 0, 61, 58], ⟨57, true, (153593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [39, 8, 58, 1, 38, 50], ⟨357, false, (402649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [38, 48, 17, 62, 6, 50, 34], ⟨468, true, (157729/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [34, 43, 5, 2, 7, 46, 0], ⟨478, true, (151873/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 16, 5, 18, 46, 45, 7], ⟨579, true, (81997/500000)⟩⟩, ⟨.polynomial 29, [62, 60, 1], ⟨48, true, (337873/1000000)⟩⟩, ⟨.polynomial 30, [46, 1, 45], ⟨569, true, (174997/500000)⟩⟩]
def state27 : List Endpoint := [⟨569, true, (174997/500000)⟩, ⟨48, true, (337873/1000000)⟩, ⟨579, true, (81997/500000)⟩, ⟨478, true, (151873/1000000)⟩, ⟨468, true, (157729/1000000)⟩, ⟨357, false, (402649/1000000)⟩, ⟨57, true, (153593/1000000)⟩, ⟨37, true, (287983/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨569, true, (174997/500000)⟩, ⟨48, true, (337873/1000000)⟩, ⟨357, false, (402649/1000000)⟩, ⟨57, true, (153593/1000000)⟩, ⟨37, true, (287983/1000000)⟩, ⟨347, true, (125619/500000)⟩, ⟨13, true, (6208/15625)⟩, ⟨357, true, (102309/500000)⟩, ⟨234, true, (391917/1000000)⟩, ⟨35, false, (859459/1000000)⟩, ⟨34, false, (402696860273/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (140541/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (97303139727/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 5, 6, 7, 14, 18, 35, 37, 44, 45, 46, 47, 48, 52, 53, 55, 56, 59, 61, 63, 64, 65, 66, 67, 69, 70, 71] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [4, 12, 3, 14, 2], ⟨67, true, (10199/100000)⟩⟩, ⟨.polynomial 15, [26, 13, 18, 0, 23, 15, 10], ⟨467, true, (112831/1000000)⟩⟩, ⟨.polynomial 19, [26, 1, 16], ⟨37, true, (28799/100000)⟩⟩, ⟨.polynomial 20, [24, 2, 1], ⟨46, true, (307821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [14, 9, 25, 1, 13, 21], ⟨357, false, (5033/12500)⟩⟩]
def state28 : List Endpoint := [⟨357, false, (5033/12500)⟩, ⟨46, true, (307821/1000000)⟩, ⟨37, true, (28799/100000)⟩, ⟨467, true, (112831/1000000)⟩, ⟨67, true, (10199/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-6208/15625),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-337873/1000000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-391917/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-174997/500000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-102309/500000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((5033/12500),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-307821/1000000),[])]
def factor16 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor27 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (6208/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((6208/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (337873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((337873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (391917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((391917/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (174997/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((174997/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (102309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((102309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (5033/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((5033/12500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (307821/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((307821/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((16041/125000),(405701/1000000)), ((12511/100000),(9619/25000)), ((371701/500000),(849671/1000000)), ((371701/500000),(849671/1000000)), ((371701/500000),(849671/1000000)), ((371701/500000),(108959/125000)), ((192547/500000),(24027/40000)), ((36737/250000),(172331/500000)), ((350119/1000000),(125061/200000)), ((393959/1000000),(591673/1000000)), ((921003/1000000),1), ((116599/500000),(492909/1000000)), ((12511/100000),(441961/1000000)), ((888083/1000000),1)]

def box0 : Box := [((126537/1000000),(205609/500000)), ((62249/500000),(80691/200000)), ((181881/250000),(3431/4000)), ((729849/1000000),(859459/1000000)), ((181881/250000),(859459/1000000)), ((181881/250000),(873499/1000000)), ((18917/50000),(614689/1000000)), ((5763/40000),(376913/1000000)), ((16189/50000),(655449/1000000)), ((195543/500000),(159009/250000)), ((900939/1000000),1), ((205681/1000000),(260793/500000)), ((62249/500000),(486679/1000000)), ((217823/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(126537/1000000)⟩, ⟨1,11,true,(205681/1000000)⟩, ⟨2,3,true,(729849/1000000)⟩, ⟨3,0,false,(205609/500000)⟩, ⟨4,11,false,(260793/500000)⟩, ⟨5,1,false,(80691/200000)⟩, ⟨6,2,false,(3431/4000)⟩, ⟨6,10,true,(900939/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((126537/1000000),(205609/500000)), ((62249/500000),(80691/200000)), ((181881/250000),(3431/4000)), ((729849/1000000),(859459/1000000)), ((181881/250000),(859459/1000000)), ((181881/250000),(873463/1000000)), ((18917/50000),(121959/200000)), ((5763/40000),(376913/1000000)), ((81221/250000),(644641/1000000)), ((195543/500000),(159009/250000)), ((900939/1000000),1), ((205681/1000000),(103629/200000)), ((62249/500000),(56319/125000)), ((875201/1000000),1)]
def cutGroup1 : List Cut := [⟨6,11,false,(103629/200000)⟩, ⟨7,5,false,(873463/1000000)⟩, ⟨7,13,true,(875201/1000000)⟩, ⟨8,12,false,(56319/125000)⟩, ⟨9,6,false,(121959/200000)⟩, ⟨10,8,false,(654219/1000000)⟩, ⟨11,8,true,(81221/250000)⟩, ⟨12,8,false,(644641/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((126537/1000000),(205609/500000)), ((62249/500000),(400433/1000000)), ((181881/250000),(3431/4000)), ((729849/1000000),(859459/1000000)), ((181881/250000),(859459/1000000)), ((729849/1000000),(873463/1000000)), ((190207/500000),(121959/200000)), ((72501/500000),(18509/50000)), ((66947/200000),(644641/1000000)), ((195543/500000),(607173/1000000)), ((900939/1000000),1), ((205681/1000000),(103629/200000)), ((62249/500000),(56319/125000)), ((875201/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(66947/200000)⟩, ⟨14,7,true,(72501/500000)⟩, ⟨15,7,false,(376733/1000000)⟩, ⟨16,9,false,(607173/1000000)⟩, ⟨17,1,false,(400433/1000000)⟩, ⟨17,6,true,(190207/500000)⟩, ⟨17,7,false,(18509/50000)⟩, ⟨18,5,true,(729849/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((7927/62500),(205609/500000)), ((1947/15625),(400433/1000000)), ((181881/250000),(3431/4000)), ((729849/1000000),(3431/4000)), ((181881/250000),(3431/4000)), ((729849/1000000),(54573/62500)), ((190207/500000),(121959/200000)), ((72501/500000),(180081/500000)), ((66947/200000),(644641/1000000)), ((392013/1000000),(607173/1000000)), ((900939/1000000),1), ((205681/1000000),(103629/200000)), ((1947/15625),(56319/125000)), ((875201/1000000),1)]
def cutGroup3 : List Cut := [⟨19,4,false,(3431/4000)⟩, ⟨20,0,true,(7927/62500)⟩, ⟨21,5,false,(54573/62500)⟩, ⟨22,12,true,(1947/15625)⟩, ⟨23,1,true,(1947/15625)⟩, ⟨24,7,false,(180081/500000)⟩, ⟨24,9,true,(392013/1000000)⟩, ⟨25,3,false,(3431/4000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126851/1000000),(204983/500000)), ((1947/15625),(400433/1000000)), ((729849/1000000),(425919/500000)), ((23153/31250),(3431/4000)), ((729849/1000000),(3431/4000)), ((729849/1000000),(54573/62500)), ((190207/500000),(121959/200000)), ((72501/500000),(180081/500000)), ((66947/200000),(644641/1000000)), ((392013/1000000),(607173/1000000)), ((910729/1000000),1), ((230059/1000000),(103629/200000)), ((1947/15625),(56319/125000)), ((875201/1000000),1)]
def cutGroup4 : List Cut := [⟨25,4,true,(729849/1000000)⟩, ⟨26,2,true,(729849/1000000)⟩, ⟨0,0,true,(126851/1000000)⟩, ⟨1,11,true,(230059/1000000)⟩, ⟨2,3,true,(23153/31250)⟩, ⟨3,0,false,(204983/500000)⟩, ⟨6,2,false,(425919/500000)⟩, ⟨6,10,true,(910729/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126851/1000000),(204983/500000)), ((1947/15625),(98083/250000)), ((729849/1000000),(425919/500000)), ((23153/31250),(3431/4000)), ((729849/1000000),(3431/4000)), ((729849/1000000),(873149/1000000)), ((190207/500000),(120773/200000)), ((72501/500000),(180081/500000)), ((43247/125000),(632331/1000000)), ((392013/1000000),(607173/1000000)), ((910729/1000000),1), ((230059/1000000),(513499/1000000)), ((1947/15625),(1121/2500)), ((877517/1000000),1)]
def cutGroup5 : List Cut := [⟨6,11,false,(513499/1000000)⟩, ⟨7,5,false,(873149/1000000)⟩, ⟨7,13,true,(877517/1000000)⟩, ⟨8,12,false,(1121/2500)⟩, ⟨9,6,false,(120773/200000)⟩, ⟨27,1,false,(98083/250000)⟩, ⟨12,8,false,(632331/1000000)⟩, ⟨13,8,true,(43247/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63941/500000),(204983/500000)), ((1947/15625),(24491/62500)), ((729849/1000000),(425919/500000)), ((23153/31250),(3431/4000)), ((729849/1000000),(425919/500000)), ((23153/31250),(436059/500000)), ((191069/500000),(120773/200000)), ((73051/500000),(180081/500000)), ((43247/125000),(632331/1000000)), ((392013/1000000),(300057/500000)), ((910729/1000000),1), ((230059/1000000),(513499/1000000)), ((1947/15625),(1121/2500)), ((877517/1000000),1)]
def cutGroup6 : List Cut := [⟨14,7,true,(73051/500000)⟩, ⟨16,9,false,(300057/500000)⟩, ⟨17,1,false,(24491/62500)⟩, ⟨17,6,true,(191069/500000)⟩, ⟨18,5,true,(23153/31250)⟩, ⟨19,4,false,(425919/500000)⟩, ⟨20,0,true,(63941/500000)⟩, ⟨21,5,false,(436059/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15993/125000),(204983/500000)), ((781/6250),(24491/62500)), ((23153/31250),(425919/500000)), ((23153/31250),(425919/500000)), ((23153/31250),(425919/500000)), ((23153/31250),(436059/500000)), ((191069/500000),(120773/200000)), ((73051/500000),(353103/1000000)), ((43247/125000),(632331/1000000)), ((393113/1000000),(300057/500000)), ((910729/1000000),1), ((230059/1000000),(513499/1000000)), ((781/6250),(1121/2500)), ((877517/1000000),1)]
def cutGroup7 : List Cut := [⟨22,12,true,(781/6250)⟩, ⟨23,1,true,(781/6250)⟩, ⟨24,7,false,(353103/1000000)⟩, ⟨24,9,true,(393113/1000000)⟩, ⟨25,3,false,(425919/500000)⟩, ⟨25,4,true,(23153/31250)⟩, ⟨26,2,true,(23153/31250)⟩, ⟨0,0,true,(15993/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15993/125000),(405701/1000000)), ((12497/100000),(78351/200000)), ((23153/31250),(849671/1000000)), ((371701/500000),(425919/500000)), ((23153/31250),(425919/500000)), ((23153/31250),(436059/500000)), ((191069/500000),(120773/200000)), ((73051/500000),(353103/1000000)), ((43247/125000),(632331/1000000)), ((393113/1000000),(300057/500000)), ((921003/1000000),1), ((116599/500000),(513499/1000000)), ((12497/100000),(1121/2500)), ((877517/1000000),1)]
def cutGroup8 : List Cut := [⟨28,1,true,(12497/100000)⟩, ⟨1,11,true,(116599/500000)⟩, ⟨2,3,true,(371701/500000)⟩, ⟨3,0,false,(405701/1000000)⟩, ⟨29,12,true,(12497/100000)⟩, ⟨5,1,false,(78351/200000)⟩, ⟨6,2,false,(849671/1000000)⟩, ⟨6,10,true,(921003/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15993/125000),(405701/1000000)), ((12497/100000),(9619/25000)), ((23153/31250),(849671/1000000)), ((371701/500000),(425919/500000)), ((23153/31250),(425919/500000)), ((23153/31250),(436027/500000)), ((191069/500000),(24027/40000)), ((73051/500000),(353103/1000000)), ((350119/1000000),(125061/200000)), ((393113/1000000),(300057/500000)), ((921003/1000000),1), ((116599/500000),(492909/1000000)), ((12497/100000),(441961/1000000)), ((888083/1000000),1)]
def cutGroup9 : List Cut := [⟨6,11,false,(492909/1000000)⟩, ⟨7,5,false,(436027/500000)⟩, ⟨7,13,true,(888083/1000000)⟩, ⟨8,12,false,(441961/1000000)⟩, ⟨9,6,false,(24027/40000)⟩, ⟨27,1,false,(9619/25000)⟩, ⟨12,8,false,(125061/200000)⟩, ⟨13,8,true,(350119/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((16041/125000),(405701/1000000)), ((12497/100000),(9619/25000)), ((23153/31250),(849671/1000000)), ((371701/500000),(425919/500000)), ((23153/31250),(849671/1000000)), ((371701/500000),(108959/125000)), ((192547/500000),(24027/40000)), ((36737/250000),(353103/1000000)), ((350119/1000000),(125061/200000)), ((393113/1000000),(591673/1000000)), ((921003/1000000),1), ((116599/500000),(492909/1000000)), ((12511/100000),(441961/1000000)), ((888083/1000000),1)]
def cutGroup10 : List Cut := [⟨14,7,true,(36737/250000)⟩, ⟨16,9,false,(591673/1000000)⟩, ⟨17,6,true,(192547/500000)⟩, ⟨18,5,true,(371701/500000)⟩, ⟨19,4,false,(849671/1000000)⟩, ⟨20,0,true,(16041/125000)⟩, ⟨21,5,false,(108959/125000)⟩, ⟨22,12,true,(12511/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,1,true,(12511/100000)⟩, ⟨24,7,false,(172331/500000)⟩, ⟨24,9,true,(393959/1000000)⟩, ⟨25,3,false,(849671/1000000)⟩, ⟨25,4,true,(371701/500000)⟩, ⟨26,2,true,(371701/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  exact coordinate_bounds p hbox hs hstate28


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmmpm
